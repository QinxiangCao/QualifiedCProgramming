From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.quicksort_func_ptr.quicksort_lib.
Local Open Scope sac.

Module Specs.
Module quicksort_int.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
((  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (( &( "compare_int" ) ))))))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort_int.
Module quicksort.
Definition default : naive_C_Rules.Spec ([ * i32; i32;  * (fn (i32, i32) i32)], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32;  * (fn (i32, i32) i32)], void)%ctype
  (fun '((_ as arr), ((_ as n), (_ as cmp))) =>
((  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))))
  (fun '((_ as arr), ((_ as n), (_ as cmp))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
(  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp)))))
  F.
End quicksort.
Module quicksort_range.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], void)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as left), ((_ as right), (_ as cmp))))) =>
((  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))))
  (fun '((_ as arr), ((_ as n), ((_ as left), ((_ as right), (_ as cmp))))) (_ : unit) =>
  (EX (l1: (@list Z)) ,
(  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp)))))
  F.
End quicksort_range.
Module partition.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], i32)%ctype :=
  fun F =>
ALL (l: (@list Z)),
ALL (cmp0: Z),
HoareFun ([ * i32; i32; i32; i32;  * (fn (i32, i32) i32)], i32)%ctype
  (fun '((_ as arr), ((_ as n), ((_ as low), ((_ as high), (_ as cmp))))) =>
((  “ (cmp = cmp0) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (IntArray.full arr n l )
&&
(int_compare_spec (cmp0)))))
  (fun '((_ as arr), ((_ as n), ((_ as low), ((_ as high), (_ as cmp))))) retval =>
  (EX (l1: (@list Z)) ,
(  “ (low <= retval) ”
  &&  “ (retval <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ (partitioned_at l1 low high retval ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp0)))))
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
  ((IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth j l 0)) (l)))) )))
  F.
End swap.
Module compare_int.
Definition default : naive_C_Rules.Spec ([i32; i32], i32)%ctype :=
  fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F.
End compare_int.
End Specs.

Module FnPtrSpec.
Module quicksort_int.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_int" ) ) Specs.quicksort_int.default.
End quicksort_int.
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
Module compare_int.
Definition default : Assertion :=
  func_ptr_spec ( &( "compare_int" ) ) Specs.compare_int.default.
End compare_int.
End FnPtrSpec.

(*----- Function compare_int -----*)

Definition compare_int_safety_wit_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition compare_int_safety_wit_2 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_int_safety_wit_3 :=
forall (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (x >= y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition compare_int_safety_wit_4 :=
forall (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (x >= y)),
  ((( &( "x" ) )) # Int  |-> x)
  **  ((( &( "y" ) )) # Int  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition compare_int_return_wit_1 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (x >= y)),
  TT && emp 
|--
  “ (int_comparison x y 0 ) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (x >= y)),
  TT && emp 
|--
  “ (int_comparison x y 0 ) ”
  &&  emp
).

Definition compare_int_return_wit_1_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x <= y)) (PreH2 : (x >= y)),
  (int_comparison x y 0 )
.

Definition compare_int_return_wit_2 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (x >= y)),
  TT && emp 
|--
  “ (int_comparison x y 1 ) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (x >= y)),
  TT && emp 
|--
  “ (int_comparison x y 1 ) ”
  &&  emp
).

Definition compare_int_return_wit_2_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x > y)) (PreH2 : (x >= y)),
  (int_comparison x y 1 )
.

Definition compare_int_return_wit_3 :=
(
forall (x: Z) (y: Z)  (PreH1 : (x < y)),
  TT && emp 
|--
  “ (int_comparison x y (-1) ) ”
  &&  emp
) \/
(
forall (x: Z) (y: Z)  (PreH1 : (x < y)),
  TT && emp 
|--
  “ (int_comparison x y (-1) ) ”
  &&  emp
).

Definition compare_int_return_wit_3_split_goal_1 :=
forall (x: Z) (y: Z)  (PreH1 : (x < y)),
  (int_comparison x y (-1) )
.

(*----- Function swap -----*)

Definition swap_return_wit_1 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth j l 0)) (l)))) )
|--
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth j l 0)) (l)))) )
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
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
(  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full arr n l )
  **  ((( &( "pivot" ) )) # Int  |-> (Znth high l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
(int_compare_spec (cmp0)))
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_safety_wit_2 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
(  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full arr n l )
  **  ((( &( "pivot" ) )) # Int  |-> (Znth high l 0))
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
(int_compare_spec (cmp0)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_3 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (int_comparison (Znth j l1 0) pivot retval )) (PreH2 : (j < high)) (PreH3 : (pivot = (Znth high l 0))) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (Permutation l l1 )) (PreH11 : (same_outside_range l l1 low high )) (PreH12 : ((Znth high l1 0) = pivot)) (PreH13 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH14 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition partition_safety_wit_4 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_5 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '(x, y) =>
  (TT && emp ))
  (fun '(x, y) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_6 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_safety_wit_7 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '(x, y) =>
  (TT && emp ))
  (fun '(x, y) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_8 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_safety_wit_9 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '(x, y) =>
  (TT && emp ))
  (fun '(x, y) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_10 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_11 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_safety_wit_12 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth high l1 0)) (l1)))) )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_safety_wit_13 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth high l1 0)) (l1)))) )
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  ((( &( "i" ) )) # Int  |-> i)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_entail_wit_1 :=
(
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
(  (IntArray.full arr n l )
&&
(int_compare_spec (cmp0)))
|--
  EX (l1: (@list Z)) ,
(  “ ((Znth high l 0) = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ ((Znth high l1 0) = (Znth high l 0)) ”
  &&  “ ((@Forall Z) (Z.ge ((Znth high l 0))) ((@sublist Z) (low) (((low - 1 ) + 1 )) (l1)) ) ”
  &&  “ ((@Forall Z) (Z.lt ((Znth high l 0))) ((@sublist Z) (((low - 1 ) + 1 )) (low) (l1)) ) ”
  &&  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
) \/
(
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
(  TT && emp 
&&
(int_compare_spec (cmp0)))
|--
(  “ ((@Forall Z) (Z.lt ((Znth high l 0))) ((@sublist Z) (((low - 1 ) + 1 )) (low) (l)) ) ”
  &&  “ ((@Forall Z) (Z.ge ((Znth high l 0))) ((@sublist Z) (low) (((low - 1 ) + 1 )) (l)) ) ”
  &&  “ (same_outside_range l l low high ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
).

Definition partition_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  ((@Forall Z) (Z.lt ((Znth high l 0))) ((@sublist Z) (((low - 1 ) + 1 )) (low) (l)) )
.

Definition partition_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  ((@Forall Z) (Z.ge ((Znth high l 0))) ((@sublist Z) (low) (((low - 1 ) + 1 )) (l)) )
.

Definition partition_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  (same_outside_range l l low high )
.

Definition partition_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
  (Permutation l l )
.

Definition partition_entail_wit_2_1 :=
(
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) )
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  EX (l1_2: (@list Z)) ,
(  “ (pivot = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((Znth high l1_2 0) = pivot) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (((i + 1 ) + 1 )) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) (((i + 1 ) + 1 )) ((j + 1 )) (l1_2)) ) ”
  &&  (IntArray.full arr n l1_2 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
) \/
(
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  TT && emp 
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
(  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) (((i + 1 ) + 1 )) ((j + 1 )) (((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))))) ) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (((i + 1 ) + 1 )) (((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))))) ) ”
  &&  “ ((Znth high ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) 0) = pivot) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) ) ”
  &&  emp
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
).

Definition partition_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) (((i + 1 ) + 1 )) ((j + 1 )) (((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))))) )
.

Definition partition_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) (((i + 1 ) + 1 )) (((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))))) )
.

Definition partition_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((Znth high ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) 0) = pivot)
.

Definition partition_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) low high )
.

Definition partition_entail_wit_2_1_split_goal_5 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (Permutation l ((@replace_Znth Z) (j) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth j l1 0)) (l1)))) )
.

Definition partition_entail_wit_2_2 :=
(
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
  EX (l1_2: (@list Z)) ,
(  “ (pivot = (Znth high l 0)) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ ((Znth high l1_2 0) = pivot) ”
  &&  “ ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1_2)) ) ”
  &&  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) ((j + 1 )) (l1_2)) ) ”
  &&  (IntArray.full arr n l1_2 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
) \/
(
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  TT && emp 
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
(  “ ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) ((j + 1 )) (l1)) ) ”
  &&  emp
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
).

Definition partition_entail_wit_2_2_split_goal_1 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval > 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) ((j + 1 )) (l1)) )
.

Definition partition_return_wit_1 :=
(
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) ((Znth high l1 0)) (l1)))) )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
  EX (l1_2: (@list Z)) ,
(  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ (partitioned_at l1_2 low high (i + 1 ) ) ”
  &&  (IntArray.full arr n l1_2 )
&&
(int_compare_spec (cmp0)))
) \/
(
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  TT && emp 
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
(  “ (partitioned_at ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high (i + 1 ) ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) ) ”
  &&  emp
&&
(int_compare_spec (cmp0)))
).

Definition partition_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (partitioned_at ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high (i + 1 ) )
.

Definition partition_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (same_outside_range l ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high )
.

Definition partition_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (cmp0: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
  (Permutation l ((@replace_Znth Z) (high) ((Znth (i + 1 ) l1 0)) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) )
.

Definition partition_partial_solve_wit_1 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z)  (PreH1 : (cmp = cmp0)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < n)),
(  (IntArray.full arr n l )
&&
(int_compare_spec (cmp0)))
|--
(  “ (cmp = cmp0) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  (((arr + (high * sizeof(INT)))) # Int  |-> (Znth high l 0))
  **  (IntArray.missing_i arr high 0 n l )
&&
(int_compare_spec (cmp0)))
.

Definition partition_partial_solve_wit_2 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
(  “ (j < high) ”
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
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0)))))
.

Definition partition_partial_solve_wit_3 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
(  “ (j < high) ”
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
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
.

Definition partition_partial_solve_wit_4 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j < high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
(  “ (j < high) ”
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
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
.

Definition partition_partial_solve_wit_5 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z) (retval: Z)  (PreH1 : (retval <= 0)) (PreH2 : (int_comparison (Znth j l1 0) pivot retval )) (PreH3 : (j < high)) (PreH4 : (pivot = (Znth high l 0))) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 low high )) (PreH13 : ((Znth high l1 0) = pivot)) (PreH14 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH15 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
|--
(  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (retval <= 0) ”
  &&  “ (int_comparison (Znth j l1 0) pivot retval ) ”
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
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval_2 =>
  (“ (int_comparison x y retval_2 ) ”
  &&  emp))
  F))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))))
.

Definition partition_partial_solve_wit_6 :=
forall (l: (@list Z)) (cmp0: Z) (arr: Z) (n: Z) (low: Z) (high: Z) (cmp: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (pivot = (Znth high l 0))) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (Permutation l l1 )) (PreH10 : (same_outside_range l l1 low high )) (PreH11 : ((Znth high l1 0) = pivot)) (PreH12 : ((@Forall Z) (Z.ge (pivot)) ((@sublist Z) (low) ((i + 1 )) (l1)) )) (PreH13 : ((@Forall Z) (Z.lt (pivot)) ((@sublist Z) ((i + 1 )) (j) (l1)) )),
(  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
|--
(  “ (0 <= (i + 1 )) ”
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
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp0))))
.

Definition partition_which_implies_wit_1 :=
(
forall (cmp: Z) ,
(  TT && emp 
&&
(int_compare_spec (cmp)))
|--
(  TT && emp 
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F))
&&
(int_compare_spec (cmp))))
) \/
(
forall (cmp: Z) ,
(  TT && emp 
&&
(int_compare_spec (cmp)))
|--
(  TT && emp 
&&
((func_ptr_spec cmp (fun F =>
HoareFun ([i32; i32], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (TT && emp ))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (int_comparison x y retval ) ”
  &&  emp))
  F))
&&
(int_compare_spec (cmp))))
).

(*----- Function quicksort_range -----*)

Definition quicksort_range_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
(  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_range_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
(  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
(  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
  “ False ”
.

Definition quicksort_range_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_range_safety_wit_5 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  (IntArray.full arr n l1_2 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_safety_wit_6 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
(  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
  “ ((retval + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + 1 )) ”
.

Definition quicksort_range_safety_wit_7 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
(  (IntArray.full arr n l1 )
  **  ((( &( "p" ) )) # Int  |-> retval)
  **  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_range_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
(  (IntArray.full arr n l1_3 )
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))))
|--
  EX (l1_4: (@list Z)) ,
(  “ (Permutation l l1_4 ) ”
  &&  “ (same_outside_range l l1_4 left right ) ”
  &&  “ (range_nondecreasing l1_4 left right ) ”
  &&  (IntArray.full arr n l1_4 )
&&
(int_compare_spec (cmp)))
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
(  TT && emp 
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))))
|--
(  “ (range_nondecreasing l1_3 left right ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (Permutation l l1_3 ) ”
  &&  emp
&&
(int_compare_spec (cmp)))
).

Definition quicksort_range_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (range_nondecreasing l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (same_outside_range l l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (Permutation l1_2 l1_3 )) (PreH2 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (Permutation l1 l1_2 )) (PreH6 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH7 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH8 : (retval > left)) (PreH9 : (left <= retval)) (PreH10 : (retval <= right)) (PreH11 : (Permutation l l1 )) (PreH12 : (same_outside_range l l1 left right )) (PreH13 : (partitioned_at l1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= n)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < n)),
  (Permutation l l1_3 )
.

Definition quicksort_range_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  (IntArray.full arr n l1_2 )
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
  EX (l1_3: (@list Z)) ,
(  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
&&
(int_compare_spec (cmp)))
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  TT && emp 
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
(  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
&&
(int_compare_spec (cmp)))
).

Definition quicksort_range_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation l1 l1_2 )) (PreH2 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH3 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH4 : (retval < right)) (PreH5 : (retval <= left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  (IntArray.full arr n l1_2 )
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
  EX (l1_3: (@list Z)) ,
(  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
&&
(int_compare_spec (cmp)))
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  TT && emp 
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
(  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
&&
(int_compare_spec (cmp)))
).

Definition quicksort_range_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_4 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
(  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
  EX (l1: (@list Z)) ,
(  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp)))
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
(  TT && emp 
&&
(int_compare_spec (cmp)))
|--
(  “ (range_nondecreasing l left right ) ”
  &&  “ (same_outside_range l l left right ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
&&
(int_compare_spec (cmp)))
).

Definition quicksort_range_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (range_nondecreasing l left right )
.

Definition quicksort_range_return_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (same_outside_range l l left right )
.

Definition quicksort_range_return_wit_4_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (cmp: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
  (Permutation l l )
.

Definition quicksort_range_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= n)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < n)),
(  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
(  “ (cmp = cmp) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (left < right) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  (IntArray.full arr n l )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
.

Definition quicksort_range_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (left <= retval)) (PreH3 : (retval <= right)) (PreH4 : (Permutation l l1 )) (PreH5 : (same_outside_range l l1 left right )) (PreH6 : (partitioned_at l1 left right retval )) (PreH7 : (left < right)) (PreH8 : (0 <= n)) (PreH9 : (0 <= left)) (PreH10 : ((-1) <= right)) (PreH11 : (right < n)),
(  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
(  “ (0 <= n) ”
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
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
.

Definition quicksort_range_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (Permutation l1 l1_2 )) (PreH3 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH4 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (left <= retval)) (PreH7 : (retval <= right)) (PreH8 : (Permutation l l1 )) (PreH9 : (same_outside_range l l1 left right )) (PreH10 : (partitioned_at l1 left right retval )) (PreH11 : (left < right)) (PreH12 : (0 <= n)) (PreH13 : (0 <= left)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)),
(  (IntArray.full arr n l1_2 )
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
|--
(  “ (0 <= n) ”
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
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))))
.

Definition quicksort_range_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (cmp: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (left <= retval)) (PreH4 : (retval <= right)) (PreH5 : (Permutation l l1 )) (PreH6 : (same_outside_range l l1 left right )) (PreH7 : (partitioned_at l1 left right retval )) (PreH8 : (left < right)) (PreH9 : (0 <= n)) (PreH10 : (0 <= left)) (PreH11 : ((-1) <= right)) (PreH12 : (right < n)),
(  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
(  “ (0 <= n) ”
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
&&
((int_compare_spec (cmp))
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp)))))
.

(*----- Function quicksort -----*)

Definition quicksort_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)),
(  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
(  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition quicksort_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
(  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_safety_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
(  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "cmp" ) )) # Ptr  |-> cmp)
  **  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z) (l1: (@list Z))  (PreH1 : (Permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH4 : (n > 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)),
(  (IntArray.full arr n l1 )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
  EX (l1_2: (@list Z)) ,
(  “ (Permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full arr n l1_2 )
&&
(int_compare_spec (cmp)))
) \/
(
forall (l: (@list Z)) (n: Z) (cmp: Z) (l1: (@list Z))  (PreH1 : (Permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH4 : (n > 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)),
(  TT && emp 
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
|--
(  “ (increasing l1 ) ”
  &&  emp
&&
(int_compare_spec (cmp)))
).

Definition quicksort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (cmp: Z) (l1: (@list Z))  (PreH1 : (Permutation l l1 )) (PreH2 : (same_outside_range l l1 0 (n - 1 ) )) (PreH3 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH4 : (n > 0)) (PreH5 : (0 <= n)) (PreH6 : (n <= 50000)),
  (increasing l1 )
.

Definition quicksort_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
(  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
  EX (l1: (@list Z)) ,
(  “ (Permutation l l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  (IntArray.full arr n l1 )
&&
(int_compare_spec (cmp)))
) \/
(
forall (l: (@list Z)) (n: Z) (cmp: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
(  TT && emp 
&&
(int_compare_spec (cmp)))
|--
(  “ (increasing l ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
&&
(int_compare_spec (cmp)))
).

Definition quicksort_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (cmp: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  (increasing l )
.

Definition quicksort_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (cmp: Z)  (PreH1 : (n <= 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
  (Permutation l l )
.

Definition quicksort_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (cmp: Z)  (PreH1 : (n > 0)) (PreH2 : (0 <= n)) (PreH3 : (n <= 50000)),
(  (IntArray.full arr n l )
&&
(int_compare_spec (cmp)))
|--
(  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (n > 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
&&
((int_compare_spec (cmp))
&&
(int_compare_spec (cmp))))
.

(*----- Function quicksort_int -----*)

Definition quicksort_int_return_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (l1: (@list Z))  (PreH1 : (Permutation l l1 )) (PreH2 : (increasing l1 )) (PreH3 : (0 <= n)) (PreH4 : (n <= 50000)),
(  (IntArray.full arr n l1 )
&&
((int_compare_spec (( &( "compare_int" ) )))
&&
((FnPtrSpec.compare_int.default)
&&
(int_compare_spec (( &( "compare_int" ) ))))))
|--
  EX (l1_2: (@list Z)) ,
  “ (Permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full arr n l1_2 )
.

Definition quicksort_int_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 50000)),
(  (IntArray.full arr n l )
&&
((FnPtrSpec.compare_int.default)
&&
(int_compare_spec (( &( "compare_int" ) )))))
|--
(  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 50000) ”
  &&  (IntArray.full arr n l )
&&
((int_compare_spec (( &( "compare_int" ) )))
&&
((FnPtrSpec.compare_int.default)
&&
(int_compare_spec (( &( "compare_int" ) ))))))
.

Module Type VC_Correct.


Axiom proof_of_compare_int_safety_wit_1 : compare_int_safety_wit_1.
Axiom proof_of_compare_int_safety_wit_2 : compare_int_safety_wit_2.
Axiom proof_of_compare_int_safety_wit_3 : compare_int_safety_wit_3.
Axiom proof_of_compare_int_safety_wit_4 : compare_int_safety_wit_4.
Axiom proof_of_compare_int_return_wit_1 : compare_int_return_wit_1.
Axiom proof_of_compare_int_return_wit_2 : compare_int_return_wit_2.
Axiom proof_of_compare_int_return_wit_3 : compare_int_return_wit_3.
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
Axiom proof_of_partition_safety_wit_13 : partition_safety_wit_13.
Axiom proof_of_partition_entail_wit_1 : partition_entail_wit_1.
Axiom proof_of_partition_entail_wit_2_1 : partition_entail_wit_2_1.
Axiom proof_of_partition_entail_wit_2_2 : partition_entail_wit_2_2.
Axiom proof_of_partition_return_wit_1 : partition_return_wit_1.
Axiom proof_of_partition_partial_solve_wit_1 : partition_partial_solve_wit_1.
Axiom proof_of_partition_partial_solve_wit_2 : partition_partial_solve_wit_2.
Axiom proof_of_partition_partial_solve_wit_3 : partition_partial_solve_wit_3.
Axiom proof_of_partition_partial_solve_wit_4 : partition_partial_solve_wit_4.
Axiom proof_of_partition_partial_solve_wit_5 : partition_partial_solve_wit_5.
Axiom proof_of_partition_partial_solve_wit_6 : partition_partial_solve_wit_6.
Axiom proof_of_partition_which_implies_wit_1 : partition_which_implies_wit_1.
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
Axiom proof_of_quicksort_safety_wit_4 : quicksort_safety_wit_4.
Axiom proof_of_quicksort_return_wit_1 : quicksort_return_wit_1.
Axiom proof_of_quicksort_return_wit_2 : quicksort_return_wit_2.
Axiom proof_of_quicksort_partial_solve_wit_1 : quicksort_partial_solve_wit_1.
Axiom proof_of_quicksort_int_return_wit_1 : quicksort_int_return_wit_1.
Axiom proof_of_quicksort_int_partial_solve_wit_1 : quicksort_int_partial_solve_wit_1.

End VC_Correct.
