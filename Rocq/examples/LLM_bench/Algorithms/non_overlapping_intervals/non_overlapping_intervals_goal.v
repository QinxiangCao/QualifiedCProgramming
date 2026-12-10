From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_lib.
Local Open Scope sac.

Module Specs.
Module eraseOverlapIntervals.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], i32)%ctype :=
  fun F =>
ALL (st_l: (@list Z)),
ALL (ed_l: (@list Z)),
ALL (ps: (@list interval)),
HoareFun ([ * i32;  * i32; i32], i32)%ctype
  (fun '((_ as st), ((_ as ed), (_ as intervalsSize))) =>
  (“ (0 <= intervalsSize) ”
  &&  “ (intervalsSize <= 1000) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) st_l ) ”
  &&  “ ((@Forall2 Z Z) Z.lt st_l ed_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ed_l ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )))
  (fun '((_ as st), ((_ as ed), (_ as intervalsSize))) retval =>
  (EX (st1: (@list Z))  (ed1: (@list Z)) ,
  “ (MinimumRemovals ps retval ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )))
  F.
End eraseOverlapIntervals.
Module quicksort_intervals.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (st_l: (@list Z)),
ALL (ed_l: (@list Z)),
ALL (ps: (@list interval)),
HoareFun ([ * i32;  * i32; i32], void)%ctype
  (fun '((_ as st), ((_ as ed), (_ as intervalsSize))) =>
  (“ (0 <= intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )))
  (fun '((_ as st), ((_ as ed), (_ as intervalsSize))) (_ : unit) =>
  (EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalsEndSorted ps1 ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )))
  F.
End quicksort_intervals.
Module quicksort_intervals_range.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (st_l: (@list Z)),
ALL (ed_l: (@list Z)),
ALL (ps: (@list interval)),
HoareFun ([ * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as st), ((_ as ed), ((_ as intervalsSize), ((_ as left), (_ as right))))) =>
  (“ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )))
  (fun '((_ as st), ((_ as ed), ((_ as intervalsSize), ((_ as left), (_ as right))))) (_ : unit) =>
  (EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1 left right ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )))
  F.
End quicksort_intervals_range.
Module partition_intervals.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32; i32], i32)%ctype :=
  fun F =>
ALL (st_l: (@list Z)),
ALL (ed_l: (@list Z)),
ALL (ps: (@list interval)),
HoareFun ([ * i32;  * i32; i32; i32; i32], i32)%ctype
  (fun '((_ as st), ((_ as ed), ((_ as intervalsSize), ((_ as low), (_ as high))))) =>
  (“ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )))
  (fun '((_ as st), ((_ as ed), ((_ as intervalsSize), ((_ as low), (_ as high))))) retval =>
  (EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 low high ) ”
  &&  “ (IntervalPartitionedAt ps1 low high retval ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )))
  F.
End partition_intervals.
Module swap_intervals.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32; i32; i32], void)%ctype :=
  fun F =>
ALL (n: Z),
ALL (st_l: (@list Z)),
ALL (ed_l: (@list Z)),
ALL (ps: (@list interval)),
HoareFun ([ * i32;  * i32; i32; i32], void)%ctype
  (fun '((_ as st), ((_ as ed), ((_ as i), (_ as j)))) =>
  (“ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st n st_l )
  **  (IntArray.full ed n ed_l )))
  (fun '((_ as st), ((_ as ed), ((_ as i), (_ as j)))) (_ : unit) =>
  (EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalSwappedAt ps ps1 i j ) ”
  &&  (IntArray.full st n st1 )
  **  (IntArray.full ed n ed1 )))
  F.
End swap_intervals.
End Specs.

Module FnPtrSpec.
Module eraseOverlapIntervals.
Definition default : Assertion :=
  func_ptr_spec ( &( "eraseOverlapIntervals" ) ) Specs.eraseOverlapIntervals.default.
End eraseOverlapIntervals.
Module quicksort_intervals.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_intervals" ) ) Specs.quicksort_intervals.default.
End quicksort_intervals.
Module quicksort_intervals_range.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_intervals_range" ) ) Specs.quicksort_intervals_range.default.
End quicksort_intervals_range.
Module partition_intervals.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_intervals" ) ) Specs.partition_intervals.default.
End partition_intervals.
Module swap_intervals.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_intervals" ) ) Specs.swap_intervals.default.
End swap_intervals.
End FnPtrSpec.

(*----- Function swap_intervals -----*)

Definition swap_intervals_return_wit_1 :=
(
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full ed n ((@replace_Znth Z) (j) ((Znth i ed_l 0)) (((@replace_Znth Z) (i) ((Znth j ed_l 0)) (ed_l)))) )
  **  (IntArray.full st n ((@replace_Znth Z) (j) ((Znth i st_l 0)) (((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)))) )
|--
  EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalSwappedAt ps ps1 i j ) ”
  &&  (IntArray.full st n st1 )
  **  (IntArray.full ed n ed1 )
) \/
(
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  TT && emp 
|--
  EX (ps1: (@list interval)) ,
  “ (PairIntervals ((@replace_Znth Z) (j) ((Znth i st_l 0)) (((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)))) ((@replace_Znth Z) (j) ((Znth i ed_l 0)) (((@replace_Znth Z) (i) ((Znth j ed_l 0)) (ed_l)))) ps1 ) ”
  &&  “ (IntervalSwappedAt ps ps1 i j ) ”
  &&  emp
).

Definition swap_intervals_partial_solve_wit_1 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st n st_l )
  **  (IntArray.full ed n ed_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((st + (i * sizeof(INT)))) # Int  |-> (Znth i st_l 0))
  **  (IntArray.missing_i st i 0 n st_l )
  **  (IntArray.full ed n ed_l )
.

Definition swap_intervals_partial_solve_wit_2 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st n st_l )
  **  (IntArray.full ed n ed_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((ed + (i * sizeof(INT)))) # Int  |-> (Znth i ed_l 0))
  **  (IntArray.missing_i ed i 0 n ed_l )
  **  (IntArray.full st n st_l )
.

Definition swap_intervals_partial_solve_wit_3 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full ed n ed_l )
  **  (IntArray.full st n st_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((st + (j * sizeof(INT)))) # Int  |-> (Znth j st_l 0))
  **  (IntArray.missing_i st j 0 n st_l )
  **  (IntArray.full ed n ed_l )
.

Definition swap_intervals_partial_solve_wit_4 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st n st_l )
  **  (IntArray.full ed n ed_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((st + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i st i 0 n st_l )
  **  (IntArray.full ed n ed_l )
.

Definition swap_intervals_partial_solve_wit_5 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st n ((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)) )
  **  (IntArray.full ed n ed_l )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((ed + (j * sizeof(INT)))) # Int  |-> (Znth j ed_l 0))
  **  (IntArray.missing_i ed j 0 n ed_l )
  **  (IntArray.full st n ((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)) )
.

Definition swap_intervals_partial_solve_wit_6 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full ed n ed_l )
  **  (IntArray.full st n ((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((ed + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ed i 0 n ed_l )
  **  (IntArray.full st n ((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)) )
.

Definition swap_intervals_partial_solve_wit_7 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full ed n ((@replace_Znth Z) (i) ((Znth j ed_l 0)) (ed_l)) )
  **  (IntArray.full st n ((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((st + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i st j 0 n ((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)) )
  **  (IntArray.full ed n ((@replace_Znth Z) (i) ((Znth j ed_l 0)) (ed_l)) )
.

Definition swap_intervals_partial_solve_wit_8 :=
forall (n: Z) (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (i: Z) (j: Z)  (PreH1 : (0 <= i)) (PreH2 : (i < n)) (PreH3 : (0 <= j)) (PreH4 : (j < n)) (PreH5 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st n ((@replace_Znth Z) (j) ((Znth i st_l 0)) (((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)))) )
  **  (IntArray.full ed n ((@replace_Znth Z) (i) ((Znth j ed_l 0)) (ed_l)) )
|--
  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((ed + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ed j 0 n ((@replace_Znth Z) (i) ((Znth j ed_l 0)) (ed_l)) )
  **  (IntArray.full st n ((@replace_Znth Z) (j) ((Znth i st_l 0)) (((@replace_Znth Z) (i) ((Znth j st_l 0)) (st_l)))) )
.

(*----- Function partition_intervals -----*)

Definition partition_intervals_safety_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ed intervalsSize ed_l )
  **  ((( &( "pivot_end" ) )) # Int  |-> (Znth high ed_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full st intervalsSize st_l )
|--
  “ ((low - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (low - 1 )) ”
.

Definition partition_intervals_safety_wit_2 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ed intervalsSize ed_l )
  **  ((( &( "pivot_end" ) )) # Int  |-> (Znth high ed_l 0))
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  (IntArray.full st intervalsSize st_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_intervals_safety_wit_3 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) <= pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
  **  (IntArray.full st intervalsSize st1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_intervals_safety_wit_4 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) <= pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
  **  (IntArray.full st intervalsSize st1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_intervals_safety_wit_5 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) j )) (PreH3 : ((Znth j ed1 0) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 0))) (PreH12 : (PairIntervals st1 ed1 ps1 )) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_intervals_safety_wit_6 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) j )) (PreH3 : ((Znth j ed1 0) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 0))) (PreH12 : (PairIntervals st1 ed1 ps1 )) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_intervals_safety_wit_7 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) > pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
  **  (IntArray.full st intervalsSize st1 )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition partition_intervals_safety_wit_8 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) > pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
  **  (IntArray.full st intervalsSize st1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_intervals_safety_wit_9 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : (j >= high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1 ) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 0))) (PreH9 : (PairIntervals st1 ed1 ps1 )) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
  **  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_intervals_safety_wit_10 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : (j >= high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1 ) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 0))) (PreH9 : (PairIntervals st1 ed1 ps1 )) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
  **  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_intervals_safety_wit_11 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) high )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 0))) (PreH11 : (PairIntervals st1 ed1 ps1 )) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition partition_intervals_safety_wit_12 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) high )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 0))) (PreH11 : (PairIntervals st1 ed1 ps1 )) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "low" ) )) # Int  |-> low)
  **  ((( &( "high" ) )) # Int  |-> high)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "pivot_end" ) )) # Int  |-> pivot_end)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition partition_intervals_entail_wit_1 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps )),
  (IntArray.full ed intervalsSize ed_l )
  **  (IntArray.full st intervalsSize st_l )
|--
  EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= high) ”
  &&  “ ((Znth high ed_l 0) = (Znth high ed1 0)) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (LomutoScanState ps ps1 low high (low - 1 ) low (Znth high ed_l 0) ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps )),
  TT && emp 
|--
  EX (ps1: (@list interval)) ,
  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (PairIntervals st_l ed_l ps1 ) ”
  &&  “ (LomutoScanState ps ps1 low high (low - 1 ) low (Znth high ed_l 0) ) ”
  &&  emp
).

Definition partition_intervals_entail_wit_2_1 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) j )) (PreH3 : ((Znth j ed1 0) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 0))) (PreH12 : (PairIntervals st1 ed1 ps1 )) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
|--
  EX (st1_3: (@list Z))  (ed1_3: (@list Z))  (ps1_3: (@list interval)) ,
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (pivot_end = (Znth high ed1_3 0)) ”
  &&  “ (PairIntervals st1_3 ed1_3 ps1_3 ) ”
  &&  “ (LomutoScanState ps ps1_3 low high (i + 1 ) (j + 1 ) pivot_end ) ”
  &&  (IntArray.full st intervalsSize st1_3 )
  **  (IntArray.full ed intervalsSize ed1_3 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) j )) (PreH3 : ((Znth j ed1 0) <= pivot_end)) (PreH4 : (j < high)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < intervalsSize)) (PreH8 : ((low - 1 ) <= i)) (PreH9 : (i < j)) (PreH10 : (j <= high)) (PreH11 : (pivot_end = (Znth high ed1 0))) (PreH12 : (PairIntervals st1 ed1 ps1 )) (PreH13 : (LomutoScanState ps ps1 low high i j pivot_end )),
  TT && emp 
|--
  EX (ps1_3: (@list interval)) ,
  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ ((Znth high ed1 0) = (Znth high ed1_2 0)) ”
  &&  “ (PairIntervals st1_2 ed1_2 ps1_3 ) ”
  &&  “ (LomutoScanState ps ps1_3 low high (i + 1 ) (j + 1 ) (Znth high ed1 0) ) ”
  &&  emp
).

Definition partition_intervals_entail_wit_2_2 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) > pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full ed intervalsSize ed1 )
  **  (IntArray.full st intervalsSize st1 )
|--
  EX (st1_2: (@list Z))  (ed1_2: (@list Z))  (ps1_2: (@list interval)) ,
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (pivot_end = (Znth high ed1_2 0)) ”
  &&  “ (PairIntervals st1_2 ed1_2 ps1_2 ) ”
  &&  “ (LomutoScanState ps ps1_2 low high i (j + 1 ) pivot_end ) ”
  &&  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) > pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  TT && emp 
|--
  EX (ps1_2: (@list interval)) ,
  “ (i < (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (PairIntervals st1 ed1 ps1_2 ) ”
  &&  “ (LomutoScanState ps ps1_2 low high i (j + 1 ) (Znth high ed1 0) ) ”
  &&  emp
).

Definition partition_intervals_return_wit_1 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) high )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 0))) (PreH11 : (PairIntervals st1 ed1 ps1 )) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
|--
  EX (st1_3: (@list Z))  (ed1_3: (@list Z))  (ps1_3: (@list interval)) ,
  “ (PairIntervals st1_3 ed1_3 ps1_3 ) ”
  &&  “ (IntervalPermutation ps ps1_3 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1_3 low high ) ”
  &&  “ (IntervalPartitionedAt ps1_3 low high (i + 1 ) ) ”
  &&  (IntArray.full st intervalsSize st1_3 )
  **  (IntArray.full ed intervalsSize ed1_3 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalSwappedAt ps1 ps1_2 (i + 1 ) high )) (PreH3 : (j >= high)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < intervalsSize)) (PreH7 : ((low - 1 ) <= i)) (PreH8 : (i < j)) (PreH9 : (j <= high)) (PreH10 : (pivot_end = (Znth high ed1 0))) (PreH11 : (PairIntervals st1 ed1 ps1 )) (PreH12 : (LomutoScanState ps ps1 low high i j pivot_end )),
  TT && emp 
|--
  EX (ps1_3: (@list interval)) ,
  “ (PairIntervals st1_2 ed1_2 ps1_3 ) ”
  &&  “ (IntervalPermutation ps ps1_3 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1_3 low high ) ”
  &&  “ (IntervalPartitionedAt ps1_3 low high (i + 1 ) ) ”
  &&  emp
).

Definition partition_intervals_partial_solve_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z)  (PreH1 : (0 <= low)) (PreH2 : (low <= high)) (PreH3 : (high < intervalsSize)) (PreH4 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (((ed + (high * sizeof(INT)))) # Int  |-> (Znth high ed_l 0))
  **  (IntArray.missing_i ed high 0 intervalsSize ed_l )
  **  (IntArray.full st intervalsSize st_l )
.

Definition partition_intervals_partial_solve_wit_2 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : (j < high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1 ) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 0))) (PreH9 : (PairIntervals st1 ed1 ps1 )) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  “ (j < high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (pivot_end = (Znth high ed1 0)) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (LomutoScanState ps ps1 low high i j pivot_end ) ”
  &&  (((ed + (j * sizeof(INT)))) # Int  |-> (Znth j ed1 0))
  **  (IntArray.missing_i ed j 0 intervalsSize ed1 )
  **  (IntArray.full st intervalsSize st1 )
.

Definition partition_intervals_partial_solve_wit_3 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : ((Znth j ed1 0) <= pivot_end)) (PreH2 : (j < high)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < intervalsSize)) (PreH6 : ((low - 1 ) <= i)) (PreH7 : (i < j)) (PreH8 : (j <= high)) (PreH9 : (pivot_end = (Znth high ed1 0))) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full ed intervalsSize ed1 )
  **  (IntArray.full st intervalsSize st1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < intervalsSize) ”
  &&  “ (0 <= j) ”
  &&  “ (j < intervalsSize) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ ((Znth j ed1 0) <= pivot_end) ”
  &&  “ (j < high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (pivot_end = (Znth high ed1 0)) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (LomutoScanState ps ps1 low high i j pivot_end ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
.

Definition partition_intervals_partial_solve_wit_4 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (low: Z) (high: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (i: Z) (j: Z) (pivot_end: Z)  (PreH1 : (j >= high)) (PreH2 : (0 <= low)) (PreH3 : (low <= high)) (PreH4 : (high < intervalsSize)) (PreH5 : ((low - 1 ) <= i)) (PreH6 : (i < j)) (PreH7 : (j <= high)) (PreH8 : (pivot_end = (Znth high ed1 0))) (PreH9 : (PairIntervals st1 ed1 ps1 )) (PreH10 : (LomutoScanState ps ps1 low high i j pivot_end )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < intervalsSize) ”
  &&  “ (0 <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (j >= high) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < intervalsSize) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (j <= high) ”
  &&  “ (pivot_end = (Znth high ed1 0)) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (LomutoScanState ps ps1 low high i j pivot_end ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
.

(*----- Function quicksort_intervals_range -----*)

Definition quicksort_intervals_range_safety_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalSameOutsideRange ps ps1 left right )) (PreH5 : (IntervalPartitionedAt ps1 left right retval )) (PreH6 : (left < right)) (PreH7 : (0 <= intervalsSize)) (PreH8 : (0 <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval - 1 )) ”
.

Definition quicksort_intervals_range_safety_wit_2 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalSameOutsideRange ps ps1 left right )) (PreH5 : (IntervalPartitionedAt ps1 left right retval )) (PreH6 : (left < right)) (PreH7 : (0 <= intervalsSize)) (PreH8 : (0 <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_intervals_range_safety_wit_3 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z)  (PreH1 : (pivot < right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps )) (PreH9 : (IntervalPermutation ps current_ps )) (PreH10 : (IntervalSameOutsideRange ps current_ps left right )) (PreH11 : (IntervalPartitionedAt current_ps left right pivot )) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
|--
  “ ((pivot + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pivot + 1 )) ”
.

Definition quicksort_intervals_range_safety_wit_4 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z)  (PreH1 : (pivot < right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps )) (PreH9 : (IntervalPermutation ps current_ps )) (PreH10 : (IntervalSameOutsideRange ps current_ps left right )) (PreH11 : (IntervalPartitionedAt current_ps left right pivot )) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "pivot" ) )) # Int  |-> pivot)
  **  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_intervals_range_entail_wit_1_1 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalPermutation ps1 ps1_2 )) (PreH3 : (IntervalSameOutsideRange ps1 ps1_2 left (retval - 1 ) )) (PreH4 : (IntervalsEndSortedRange ps1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (PairIntervals st1 ed1 ps1 )) (PreH7 : (IntervalPermutation ps ps1 )) (PreH8 : (IntervalSameOutsideRange ps ps1 left right )) (PreH9 : (IntervalPartitionedAt ps1 left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= intervalsSize)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < intervalsSize)) (PreH15 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
|--
  EX (current_st: (@list Z))  (current_ed: (@list Z))  (current_ps: (@list interval)) ,
  “ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (PairIntervals current_st current_ed current_ps ) ”
  &&  “ (IntervalPermutation ps current_ps ) ”
  &&  “ (IntervalSameOutsideRange ps current_ps left right ) ”
  &&  “ (IntervalPartitionedAt current_ps left right retval ) ”
  &&  “ (IntervalsEndSortedRange current_ps left (retval - 1 ) ) ”
  &&  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z) (st1_2: (@list Z)) (ed1_2: (@list Z)) (ps1_2: (@list interval))  (PreH1 : (PairIntervals st1_2 ed1_2 ps1_2 )) (PreH2 : (IntervalPermutation ps1 ps1_2 )) (PreH3 : (IntervalSameOutsideRange ps1 ps1_2 left (retval - 1 ) )) (PreH4 : (IntervalsEndSortedRange ps1_2 left (retval - 1 ) )) (PreH5 : (retval > left)) (PreH6 : (PairIntervals st1 ed1 ps1 )) (PreH7 : (IntervalPermutation ps ps1 )) (PreH8 : (IntervalSameOutsideRange ps ps1 left right )) (PreH9 : (IntervalPartitionedAt ps1 left right retval )) (PreH10 : (left < right)) (PreH11 : (0 <= intervalsSize)) (PreH12 : (0 <= left)) (PreH13 : ((-1) <= right)) (PreH14 : (right < intervalsSize)) (PreH15 : (PairIntervals st_l ed_l ps )),
  TT && emp 
|--
  EX (current_ps: (@list interval)) ,
  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (PairIntervals st1_2 ed1_2 current_ps ) ”
  &&  “ (IntervalPermutation ps current_ps ) ”
  &&  “ (IntervalSameOutsideRange ps current_ps left right ) ”
  &&  “ (IntervalPartitionedAt current_ps left right retval ) ”
  &&  “ (IntervalsEndSortedRange current_ps left (retval - 1 ) ) ”
  &&  emp
).

Definition quicksort_intervals_range_entail_wit_1_2 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (retval <= left)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalSameOutsideRange ps ps1 left right )) (PreH5 : (IntervalPartitionedAt ps1 left right retval )) (PreH6 : (left < right)) (PreH7 : (0 <= intervalsSize)) (PreH8 : (0 <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  EX (current_st: (@list Z))  (current_ed: (@list Z))  (current_ps: (@list interval)) ,
  “ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (PairIntervals current_st current_ed current_ps ) ”
  &&  “ (IntervalPermutation ps current_ps ) ”
  &&  “ (IntervalSameOutsideRange ps current_ps left right ) ”
  &&  “ (IntervalPartitionedAt current_ps left right retval ) ”
  &&  “ (IntervalsEndSortedRange current_ps left (retval - 1 ) ) ”
  &&  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (retval <= left)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalSameOutsideRange ps ps1 left right )) (PreH5 : (IntervalPartitionedAt ps1 left right retval )) (PreH6 : (left < right)) (PreH7 : (0 <= intervalsSize)) (PreH8 : (0 <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps )),
  TT && emp 
|--
  EX (current_ps: (@list interval)) ,
  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (PairIntervals st1 ed1 current_ps ) ”
  &&  “ (IntervalPermutation ps current_ps ) ”
  &&  “ (IntervalSameOutsideRange ps current_ps left right ) ”
  &&  “ (IntervalPartitionedAt current_ps left right retval ) ”
  &&  “ (IntervalsEndSortedRange current_ps left (retval - 1 ) ) ”
  &&  emp
).

Definition quicksort_intervals_range_return_wit_1 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (PairIntervals st1 ed1 ps1 )) (PreH2 : (IntervalPermutation current_ps ps1 )) (PreH3 : (IntervalSameOutsideRange current_ps ps1 (pivot + 1 ) right )) (PreH4 : (IntervalsEndSortedRange ps1 (pivot + 1 ) right )) (PreH5 : (pivot < right)) (PreH6 : (0 <= intervalsSize)) (PreH7 : (0 <= left)) (PreH8 : (left < right)) (PreH9 : (right < intervalsSize)) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (PairIntervals current_st current_ed current_ps )) (PreH13 : (IntervalPermutation ps current_ps )) (PreH14 : (IntervalSameOutsideRange ps current_ps left right )) (PreH15 : (IntervalPartitionedAt current_ps left right pivot )) (PreH16 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  EX (st1_2: (@list Z))  (ed1_2: (@list Z))  (ps1_2: (@list interval)) ,
  “ (PairIntervals st1_2 ed1_2 ps1_2 ) ”
  &&  “ (IntervalPermutation ps ps1_2 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1_2 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1_2 left right ) ”
  &&  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (PairIntervals st1 ed1 ps1 )) (PreH2 : (IntervalPermutation current_ps ps1 )) (PreH3 : (IntervalSameOutsideRange current_ps ps1 (pivot + 1 ) right )) (PreH4 : (IntervalsEndSortedRange ps1 (pivot + 1 ) right )) (PreH5 : (pivot < right)) (PreH6 : (0 <= intervalsSize)) (PreH7 : (0 <= left)) (PreH8 : (left < right)) (PreH9 : (right < intervalsSize)) (PreH10 : (left <= pivot)) (PreH11 : (pivot <= right)) (PreH12 : (PairIntervals current_st current_ed current_ps )) (PreH13 : (IntervalPermutation ps current_ps )) (PreH14 : (IntervalSameOutsideRange ps current_ps left right )) (PreH15 : (IntervalPartitionedAt current_ps left right pivot )) (PreH16 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  TT && emp 
|--
  EX (ps1_2: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1_2 ) ”
  &&  “ (IntervalPermutation ps ps1_2 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1_2 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1_2 left right ) ”
  &&  emp
).

Definition quicksort_intervals_range_return_wit_2 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z)  (PreH1 : (pivot >= right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps )) (PreH9 : (IntervalPermutation ps current_ps )) (PreH10 : (IntervalSameOutsideRange ps current_ps left right )) (PreH11 : (IntervalPartitionedAt current_ps left right pivot )) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
|--
  EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1 left right ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z)  (PreH1 : (pivot >= right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps )) (PreH9 : (IntervalPermutation ps current_ps )) (PreH10 : (IntervalSameOutsideRange ps current_ps left right )) (PreH11 : (IntervalPartitionedAt current_ps left right pivot )) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  TT && emp 
|--
  EX (ps1: (@list interval)) ,
  “ (PairIntervals current_st current_ed ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1 left right ) ”
  &&  emp
).

Definition quicksort_intervals_range_return_wit_3 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  EX (st1: (@list Z))  (ed1: (@list Z))  (ps1: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1 left right ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps )),
  TT && emp 
|--
  EX (ps1: (@list interval)) ,
  “ (PairIntervals st_l ed_l ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 left right ) ”
  &&  “ (IntervalsEndSortedRange ps1 left right ) ”
  &&  emp
).

Definition quicksort_intervals_range_partial_solve_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : ((-1) <= right)) (PreH5 : (right < intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
.

Definition quicksort_intervals_range_partial_solve_wit_2_pure :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalSameOutsideRange ps ps1 left right )) (PreH5 : (IntervalPartitionedAt ps1 left right retval )) (PreH6 : (left < right)) (PreH7 : (0 <= intervalsSize)) (PreH8 : (0 <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) < intervalsSize) ”
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (intervalsSize <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (intervalsSize >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (IntervalPermutation ps ps1 )) (PreH12 : (IntervalSameOutsideRange ps ps1 left right )) (PreH13 : (IntervalPartitionedAt ps1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= intervalsSize)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < intervalsSize)) (PreH19 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) < intervalsSize) ”
).

Definition quicksort_intervals_range_partial_solve_wit_2_pure_split_goal_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (right <= INT_MAX)) (PreH2 : (left <= INT_MAX)) (PreH3 : (intervalsSize <= INT_MAX)) (PreH4 : (retval <= INT_MAX)) (PreH5 : (right >= INT_MIN)) (PreH6 : (left >= INT_MIN)) (PreH7 : (intervalsSize >= INT_MIN)) (PreH8 : (retval >= INT_MIN)) (PreH9 : (retval > left)) (PreH10 : (PairIntervals st1 ed1 ps1 )) (PreH11 : (IntervalPermutation ps ps1 )) (PreH12 : (IntervalSameOutsideRange ps ps1 left right )) (PreH13 : (IntervalPartitionedAt ps1 left right retval )) (PreH14 : (left < right)) (PreH15 : (0 <= intervalsSize)) (PreH16 : (0 <= left)) (PreH17 : ((-1) <= right)) (PreH18 : (right < intervalsSize)) (PreH19 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "pivot" ) )) # Int  |-> retval)
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
|--
  “ ((retval - 1 ) < intervalsSize) ”
.

Definition quicksort_intervals_range_partial_solve_wit_2_aux :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval)) (retval: Z)  (PreH1 : (retval > left)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalSameOutsideRange ps ps1 left right )) (PreH5 : (IntervalPartitionedAt ps1 left right retval )) (PreH6 : (left < right)) (PreH7 : (0 <= intervalsSize)) (PreH8 : (0 <= left)) (PreH9 : ((-1) <= right)) (PreH10 : (right < intervalsSize)) (PreH11 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  “ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < intervalsSize) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (retval > left) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalSameOutsideRange ps ps1 left right ) ”
  &&  “ (IntervalPartitionedAt ps1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
.

Definition quicksort_intervals_range_partial_solve_wit_2 := quicksort_intervals_range_partial_solve_wit_2_pure -> quicksort_intervals_range_partial_solve_wit_2_aux.

Definition quicksort_intervals_range_partial_solve_wit_3 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (left: Z) (right: Z) (current_st: (@list Z)) (current_ed: (@list Z)) (current_ps: (@list interval)) (pivot: Z)  (PreH1 : (pivot < right)) (PreH2 : (0 <= intervalsSize)) (PreH3 : (0 <= left)) (PreH4 : (left < right)) (PreH5 : (right < intervalsSize)) (PreH6 : (left <= pivot)) (PreH7 : (pivot <= right)) (PreH8 : (PairIntervals current_st current_ed current_ps )) (PreH9 : (IntervalPermutation ps current_ps )) (PreH10 : (IntervalSameOutsideRange ps current_ps left right )) (PreH11 : (IntervalPartitionedAt current_ps left right pivot )) (PreH12 : (IntervalsEndSortedRange current_ps left (pivot - 1 ) )),
  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
|--
  “ (0 <= intervalsSize) ”
  &&  “ (0 <= (pivot + 1 )) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (PairIntervals current_st current_ed current_ps ) ”
  &&  “ (pivot < right) ”
  &&  “ (0 <= intervalsSize) ”
  &&  “ (0 <= left) ”
  &&  “ (left < right) ”
  &&  “ (right < intervalsSize) ”
  &&  “ (left <= pivot) ”
  &&  “ (pivot <= right) ”
  &&  “ (PairIntervals current_st current_ed current_ps ) ”
  &&  “ (IntervalPermutation ps current_ps ) ”
  &&  “ (IntervalSameOutsideRange ps current_ps left right ) ”
  &&  “ (IntervalPartitionedAt current_ps left right pivot ) ”
  &&  “ (IntervalsEndSortedRange current_ps left (pivot - 1 ) ) ”
  &&  (IntArray.full st intervalsSize current_st )
  **  (IntArray.full ed intervalsSize current_ed )
.

(*----- Function quicksort_intervals -----*)

Definition quicksort_intervals_safety_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z)  (PreH1 : (0 <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ ((intervalsSize - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (intervalsSize - 1 )) ”
.

Definition quicksort_intervals_safety_wit_2 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z)  (PreH1 : (0 <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_intervals_safety_wit_3 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z)  (PreH1 : (0 <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_intervals_return_wit_1 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (PairIntervals st1 ed1 ps1 )) (PreH2 : (IntervalPermutation ps ps1 )) (PreH3 : (IntervalSameOutsideRange ps ps1 0 (intervalsSize - 1 ) )) (PreH4 : (IntervalsEndSortedRange ps1 0 (intervalsSize - 1 ) )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  EX (st1_2: (@list Z))  (ed1_2: (@list Z))  (ps1_2: (@list interval)) ,
  “ (PairIntervals st1_2 ed1_2 ps1_2 ) ”
  &&  “ (IntervalPermutation ps ps1_2 ) ”
  &&  “ (IntervalsEndSorted ps1_2 ) ”
  &&  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (PairIntervals st1 ed1 ps1 )) (PreH2 : (IntervalPermutation ps ps1 )) (PreH3 : (IntervalSameOutsideRange ps ps1 0 (intervalsSize - 1 ) )) (PreH4 : (IntervalsEndSortedRange ps1 0 (intervalsSize - 1 ) )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (PairIntervals st_l ed_l ps )),
  TT && emp 
|--
  EX (ps1_2: (@list interval)) ,
  “ (PairIntervals st1 ed1 ps1_2 ) ”
  &&  “ (IntervalPermutation ps ps1_2 ) ”
  &&  “ (IntervalsEndSorted ps1_2 ) ”
  &&  emp
).

Definition quicksort_intervals_partial_solve_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z)  (PreH1 : (0 <= intervalsSize)) (PreH2 : (PairIntervals st_l ed_l ps )),
  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ (0 <= intervalsSize) ”
  &&  “ (0 <= 0) ”
  &&  “ ((-1) <= (intervalsSize - 1 )) ”
  &&  “ ((intervalsSize - 1 ) < intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  “ (0 <= intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
.

(*----- Function eraseOverlapIntervals -----*)

Definition eraseOverlapIntervals_safety_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (PairIntervals st1 ed1 ps1 )) (PreH2 : (IntervalPermutation ps ps1 )) (PreH3 : (IntervalsEndSorted ps1 )) (PreH4 : (0 <= intervalsSize)) (PreH5 : (intervalsSize <= 1000)) (PreH6 : (PairIntervals st_l ed_l ps )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH8 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH9 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eraseOverlapIntervals_safety_wit_2 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize = 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eraseOverlapIntervals_safety_wit_3 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize <> 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  ((( &( "kept" ) )) # Int  |->_)
  **  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eraseOverlapIntervals_safety_wit_4 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize <> 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  ((( &( "last_end" ) )) # Int  |->_)
  **  ((( &( "kept" ) )) # Int  |-> 1)
  **  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition eraseOverlapIntervals_safety_wit_5 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize <> 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.full ed intervalsSize ed1 )
  **  ((( &( "last_end" ) )) # Int  |-> (Znth 0 ed1 0))
  **  ((( &( "kept" ) )) # Int  |-> 1)
  **  (IntArray.full st intervalsSize st1 )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eraseOverlapIntervals_safety_wit_6 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "last_end" ) )) # Int  |-> last_end)
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ ((kept + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (kept + 1 )) ”
.

Definition eraseOverlapIntervals_safety_wit_7 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "last_end" ) )) # Int  |-> last_end)
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eraseOverlapIntervals_safety_wit_8 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full ed intervalsSize sorted_ed )
  **  (IntArray.full st intervalsSize sorted_st )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> (kept + 1 ))
  **  ((( &( "last_end" ) )) # Int  |-> (Znth i sorted_ed 0))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition eraseOverlapIntervals_safety_wit_9 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full ed intervalsSize sorted_ed )
  **  (IntArray.full st intervalsSize sorted_st )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> (kept + 1 ))
  **  ((( &( "last_end" ) )) # Int  |-> (Znth i sorted_ed 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eraseOverlapIntervals_safety_wit_10 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "last_end" ) )) # Int  |-> last_end)
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition eraseOverlapIntervals_safety_wit_11 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "last_end" ) )) # Int  |-> last_end)
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition eraseOverlapIntervals_safety_wit_12 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH8 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH9 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH10 : (IntervalPermutation ps sorted_ps )) (PreH11 : (IntervalsEndSorted sorted_ps )) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end )),
  ((( &( "st" ) )) # Ptr  |-> st)
  **  ((( &( "ed" ) )) # Ptr  |-> ed)
  **  ((( &( "intervalsSize" ) )) # Int  |-> intervalsSize)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "last_end" ) )) # Int  |-> last_end)
  **  (IntArray.full st intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ ((intervalsSize - kept ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (intervalsSize - kept )) ”
.

Definition eraseOverlapIntervals_entail_wit_1 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize <> 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (IntArray.full ed intervalsSize ed1 )
  **  (IntArray.full st intervalsSize st1 )
|--
  EX (sorted_st: (@list Z))  (sorted_ed: (@list Z))  (sorted_ps: (@list interval)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= intervalsSize) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (PairIntervals sorted_st sorted_ed sorted_ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) sorted_st ) ”
  &&  “ ((@Forall2 Z Z) Z.lt sorted_st sorted_ed ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) sorted_ed ) ”
  &&  “ (IntervalPermutation ps sorted_ps ) ”
  &&  “ (IntervalsEndSorted sorted_ps ) ”
  &&  “ (GreedyPrefixState sorted_ps 1 1 (Znth 0 ed1 0) ) ”
  &&  (IntArray.full st intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize <> 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  TT && emp 
|--
  EX (sorted_ps: (@list interval)) ,
  “ (1 <= 1) ”
  &&  “ (1 <= intervalsSize) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (PairIntervals st1 ed1 sorted_ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) st1 ) ”
  &&  “ ((@Forall2 Z Z) Z.lt st1 ed1 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ed1 ) ”
  &&  “ (IntervalPermutation ps sorted_ps ) ”
  &&  “ (IntervalsEndSorted sorted_ps ) ”
  &&  “ (GreedyPrefixState sorted_ps 1 1 (Znth 0 ed1 0) ) ”
  &&  emp
).

Definition eraseOverlapIntervals_entail_wit_2_1 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full ed intervalsSize sorted_ed )
  **  (IntArray.full st intervalsSize sorted_st )
|--
  EX (sorted_st_2: (@list Z))  (sorted_ed_2: (@list Z))  (sorted_ps_2: (@list interval)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= intervalsSize) ”
  &&  “ (1 <= (kept + 1 )) ”
  &&  “ ((kept + 1 ) <= (i + 1 )) ”
  &&  “ (PairIntervals sorted_st_2 sorted_ed_2 sorted_ps_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) sorted_st_2 ) ”
  &&  “ ((@Forall2 Z Z) Z.lt sorted_st_2 sorted_ed_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) sorted_ed_2 ) ”
  &&  “ (IntervalPermutation ps sorted_ps_2 ) ”
  &&  “ (IntervalsEndSorted sorted_ps_2 ) ”
  &&  “ (GreedyPrefixState sorted_ps_2 (i + 1 ) (kept + 1 ) (Znth i sorted_ed 0) ) ”
  &&  (IntArray.full st intervalsSize sorted_st_2 )
  **  (IntArray.full ed intervalsSize sorted_ed_2 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  TT && emp 
|--
  EX (sorted_ps_2: (@list interval)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= intervalsSize) ”
  &&  “ (1 <= (kept + 1 )) ”
  &&  “ ((kept + 1 ) <= (i + 1 )) ”
  &&  “ (PairIntervals sorted_st sorted_ed sorted_ps_2 ) ”
  &&  “ (IntervalPermutation ps sorted_ps_2 ) ”
  &&  “ (IntervalsEndSorted sorted_ps_2 ) ”
  &&  “ (GreedyPrefixState sorted_ps_2 (i + 1 ) (kept + 1 ) (Znth i sorted_ed 0) ) ”
  &&  emp
).

Definition eraseOverlapIntervals_entail_wit_2_2 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  EX (sorted_st_2: (@list Z))  (sorted_ed_2: (@list Z))  (sorted_ps_2: (@list interval)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= intervalsSize) ”
  &&  “ (1 <= kept) ”
  &&  “ (kept <= (i + 1 )) ”
  &&  “ (PairIntervals sorted_st_2 sorted_ed_2 sorted_ps_2 ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) sorted_st_2 ) ”
  &&  “ ((@Forall2 Z Z) Z.lt sorted_st_2 sorted_ed_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) sorted_ed_2 ) ”
  &&  “ (IntervalPermutation ps sorted_ps_2 ) ”
  &&  “ (IntervalsEndSorted sorted_ps_2 ) ”
  &&  “ (GreedyPrefixState sorted_ps_2 (i + 1 ) kept last_end ) ”
  &&  (IntArray.full st intervalsSize sorted_st_2 )
  **  (IntArray.full ed intervalsSize sorted_ed_2 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) < last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  TT && emp 
|--
  EX (sorted_ps_2: (@list interval)) ,
  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= intervalsSize) ”
  &&  “ (kept <= (i + 1 )) ”
  &&  “ (PairIntervals sorted_st sorted_ed sorted_ps_2 ) ”
  &&  “ (IntervalPermutation ps sorted_ps_2 ) ”
  &&  “ (IntervalsEndSorted sorted_ps_2 ) ”
  &&  “ (GreedyPrefixState sorted_ps_2 (i + 1 ) kept last_end ) ”
  &&  emp
).

Definition eraseOverlapIntervals_return_wit_1 :=
(
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH8 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH9 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH10 : (IntervalPermutation ps sorted_ps )) (PreH11 : (IntervalsEndSorted sorted_ps )) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  EX (st1: (@list Z))  (ed1: (@list Z)) ,
  “ (MinimumRemovals ps (intervalsSize - kept ) ) ”
  &&  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
) \/
(
forall (ps: (@list interval)) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH8 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH9 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH10 : (IntervalPermutation ps sorted_ps )) (PreH11 : (IntervalsEndSorted sorted_ps )) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end )),
  TT && emp 
|--
  “ (MinimumRemovals ps (intervalsSize - kept ) ) ”
  &&  emp
).

Definition eraseOverlapIntervals_return_wit_1_split_goal_1 :=
forall (ps: (@list interval)) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : (i >= intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH8 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH9 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH10 : (IntervalPermutation ps sorted_ps )) (PreH11 : (IntervalsEndSorted sorted_ps )) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end )),
  (MinimumRemovals ps (intervalsSize - kept ) )
.

Definition eraseOverlapIntervals_return_wit_2 :=
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize = 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  EX (st1_2: (@list Z))  (ed1_2: (@list Z)) ,
  “ (MinimumRemovals ps 0 ) ”
  &&  (IntArray.full st intervalsSize st1_2 )
  **  (IntArray.full ed intervalsSize ed1_2 )
) \/
(
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize = 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  TT && emp 
|--
  “ (MinimumRemovals ps 0 ) ”
  &&  emp
).

Definition eraseOverlapIntervals_return_wit_2_split_goal_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize = 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (MinimumRemovals ps 0 )
.

Definition eraseOverlapIntervals_partial_solve_wit_1 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z)  (PreH1 : (0 <= intervalsSize)) (PreH2 : (intervalsSize <= 1000)) (PreH3 : (PairIntervals st_l ed_l ps )) (PreH4 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH5 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH6 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
|--
  “ (0 <= intervalsSize) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  “ (0 <= intervalsSize) ”
  &&  “ (intervalsSize <= 1000) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) st_l ) ”
  &&  “ ((@Forall2 Z Z) Z.lt st_l ed_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ed_l ) ”
  &&  (IntArray.full st intervalsSize st_l )
  **  (IntArray.full ed intervalsSize ed_l )
.

Definition eraseOverlapIntervals_partial_solve_wit_2 :=
forall (st_l: (@list Z)) (ed_l: (@list Z)) (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (st1: (@list Z)) (ed1: (@list Z)) (ps1: (@list interval))  (PreH1 : (intervalsSize <> 0)) (PreH2 : (PairIntervals st1 ed1 ps1 )) (PreH3 : (IntervalPermutation ps ps1 )) (PreH4 : (IntervalsEndSorted ps1 )) (PreH5 : (0 <= intervalsSize)) (PreH6 : (intervalsSize <= 1000)) (PreH7 : (PairIntervals st_l ed_l ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) st_l )) (PreH9 : ((@Forall2 Z Z) Z.lt st_l ed_l )) (PreH10 : ((@Forall Z) (Z.ge (10000)) ed_l )),
  (IntArray.full st intervalsSize st1 )
  **  (IntArray.full ed intervalsSize ed1 )
|--
  “ (intervalsSize <> 0) ”
  &&  “ (PairIntervals st1 ed1 ps1 ) ”
  &&  “ (IntervalPermutation ps ps1 ) ”
  &&  “ (IntervalsEndSorted ps1 ) ”
  &&  “ (0 <= intervalsSize) ”
  &&  “ (intervalsSize <= 1000) ”
  &&  “ (PairIntervals st_l ed_l ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) st_l ) ”
  &&  “ ((@Forall2 Z Z) Z.lt st_l ed_l ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) ed_l ) ”
  &&  (((ed + (0 * sizeof(INT)))) # Int  |-> (Znth 0 ed1 0))
  **  (IntArray.missing_i ed 0 0 intervalsSize ed1 )
  **  (IntArray.full st intervalsSize st1 )
.

Definition eraseOverlapIntervals_partial_solve_wit_3 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : (i < intervalsSize)) (PreH2 : (1 <= i)) (PreH3 : (i <= intervalsSize)) (PreH4 : (1 <= kept)) (PreH5 : (kept <= i)) (PreH6 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH7 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH8 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH9 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH10 : (IntervalPermutation ps sorted_ps )) (PreH11 : (IntervalsEndSorted sorted_ps )) (PreH12 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ (i < intervalsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= intervalsSize) ”
  &&  “ (1 <= kept) ”
  &&  “ (kept <= i) ”
  &&  “ (PairIntervals sorted_st sorted_ed sorted_ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) sorted_st ) ”
  &&  “ ((@Forall2 Z Z) Z.lt sorted_st sorted_ed ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) sorted_ed ) ”
  &&  “ (IntervalPermutation ps sorted_ps ) ”
  &&  “ (IntervalsEndSorted sorted_ps ) ”
  &&  “ (GreedyPrefixState sorted_ps i kept last_end ) ”
  &&  (((st + (i * sizeof(INT)))) # Int  |-> (Znth i sorted_st 0))
  **  (IntArray.missing_i st i 0 intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
.

Definition eraseOverlapIntervals_partial_solve_wit_4 :=
forall (ps: (@list interval)) (st: Z) (ed: Z) (intervalsSize: Z) (sorted_st: (@list Z)) (sorted_ed: (@list Z)) (sorted_ps: (@list interval)) (i: Z) (kept: Z) (last_end: Z)  (PreH1 : ((Znth i sorted_st 0) >= last_end)) (PreH2 : (i < intervalsSize)) (PreH3 : (1 <= i)) (PreH4 : (i <= intervalsSize)) (PreH5 : (1 <= kept)) (PreH6 : (kept <= i)) (PreH7 : (PairIntervals sorted_st sorted_ed sorted_ps )) (PreH8 : ((@Forall Z) (Z.le ((-10000))) sorted_st )) (PreH9 : ((@Forall2 Z Z) Z.lt sorted_st sorted_ed )) (PreH10 : ((@Forall Z) (Z.ge (10000)) sorted_ed )) (PreH11 : (IntervalPermutation ps sorted_ps )) (PreH12 : (IntervalsEndSorted sorted_ps )) (PreH13 : (GreedyPrefixState sorted_ps i kept last_end )),
  (IntArray.full st intervalsSize sorted_st )
  **  (IntArray.full ed intervalsSize sorted_ed )
|--
  “ ((Znth i sorted_st 0) >= last_end) ”
  &&  “ (i < intervalsSize) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= intervalsSize) ”
  &&  “ (1 <= kept) ”
  &&  “ (kept <= i) ”
  &&  “ (PairIntervals sorted_st sorted_ed sorted_ps ) ”
  &&  “ ((@Forall Z) (Z.le ((-10000))) sorted_st ) ”
  &&  “ ((@Forall2 Z Z) Z.lt sorted_st sorted_ed ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) sorted_ed ) ”
  &&  “ (IntervalPermutation ps sorted_ps ) ”
  &&  “ (IntervalsEndSorted sorted_ps ) ”
  &&  “ (GreedyPrefixState sorted_ps i kept last_end ) ”
  &&  (((ed + (i * sizeof(INT)))) # Int  |-> (Znth i sorted_ed 0))
  **  (IntArray.missing_i ed i 0 intervalsSize sorted_ed )
  **  (IntArray.full st intervalsSize sorted_st )
.

Module Type VC_Correct.


Axiom proof_of_swap_intervals_return_wit_1 : swap_intervals_return_wit_1.
Axiom proof_of_swap_intervals_partial_solve_wit_1 : swap_intervals_partial_solve_wit_1.
Axiom proof_of_swap_intervals_partial_solve_wit_2 : swap_intervals_partial_solve_wit_2.
Axiom proof_of_swap_intervals_partial_solve_wit_3 : swap_intervals_partial_solve_wit_3.
Axiom proof_of_swap_intervals_partial_solve_wit_4 : swap_intervals_partial_solve_wit_4.
Axiom proof_of_swap_intervals_partial_solve_wit_5 : swap_intervals_partial_solve_wit_5.
Axiom proof_of_swap_intervals_partial_solve_wit_6 : swap_intervals_partial_solve_wit_6.
Axiom proof_of_swap_intervals_partial_solve_wit_7 : swap_intervals_partial_solve_wit_7.
Axiom proof_of_swap_intervals_partial_solve_wit_8 : swap_intervals_partial_solve_wit_8.
Axiom proof_of_partition_intervals_safety_wit_1 : partition_intervals_safety_wit_1.
Axiom proof_of_partition_intervals_safety_wit_2 : partition_intervals_safety_wit_2.
Axiom proof_of_partition_intervals_safety_wit_3 : partition_intervals_safety_wit_3.
Axiom proof_of_partition_intervals_safety_wit_4 : partition_intervals_safety_wit_4.
Axiom proof_of_partition_intervals_safety_wit_5 : partition_intervals_safety_wit_5.
Axiom proof_of_partition_intervals_safety_wit_6 : partition_intervals_safety_wit_6.
Axiom proof_of_partition_intervals_safety_wit_7 : partition_intervals_safety_wit_7.
Axiom proof_of_partition_intervals_safety_wit_8 : partition_intervals_safety_wit_8.
Axiom proof_of_partition_intervals_safety_wit_9 : partition_intervals_safety_wit_9.
Axiom proof_of_partition_intervals_safety_wit_10 : partition_intervals_safety_wit_10.
Axiom proof_of_partition_intervals_safety_wit_11 : partition_intervals_safety_wit_11.
Axiom proof_of_partition_intervals_safety_wit_12 : partition_intervals_safety_wit_12.
Axiom proof_of_partition_intervals_entail_wit_1 : partition_intervals_entail_wit_1.
Axiom proof_of_partition_intervals_entail_wit_2_1 : partition_intervals_entail_wit_2_1.
Axiom proof_of_partition_intervals_entail_wit_2_2 : partition_intervals_entail_wit_2_2.
Axiom proof_of_partition_intervals_return_wit_1 : partition_intervals_return_wit_1.
Axiom proof_of_partition_intervals_partial_solve_wit_1 : partition_intervals_partial_solve_wit_1.
Axiom proof_of_partition_intervals_partial_solve_wit_2 : partition_intervals_partial_solve_wit_2.
Axiom proof_of_partition_intervals_partial_solve_wit_3 : partition_intervals_partial_solve_wit_3.
Axiom proof_of_partition_intervals_partial_solve_wit_4 : partition_intervals_partial_solve_wit_4.
Axiom proof_of_quicksort_intervals_range_safety_wit_1 : quicksort_intervals_range_safety_wit_1.
Axiom proof_of_quicksort_intervals_range_safety_wit_2 : quicksort_intervals_range_safety_wit_2.
Axiom proof_of_quicksort_intervals_range_safety_wit_3 : quicksort_intervals_range_safety_wit_3.
Axiom proof_of_quicksort_intervals_range_safety_wit_4 : quicksort_intervals_range_safety_wit_4.
Axiom proof_of_quicksort_intervals_range_entail_wit_1_1 : quicksort_intervals_range_entail_wit_1_1.
Axiom proof_of_quicksort_intervals_range_entail_wit_1_2 : quicksort_intervals_range_entail_wit_1_2.
Axiom proof_of_quicksort_intervals_range_return_wit_1 : quicksort_intervals_range_return_wit_1.
Axiom proof_of_quicksort_intervals_range_return_wit_2 : quicksort_intervals_range_return_wit_2.
Axiom proof_of_quicksort_intervals_range_return_wit_3 : quicksort_intervals_range_return_wit_3.
Axiom proof_of_quicksort_intervals_range_partial_solve_wit_1 : quicksort_intervals_range_partial_solve_wit_1.
Axiom proof_of_quicksort_intervals_range_partial_solve_wit_2_pure : quicksort_intervals_range_partial_solve_wit_2_pure.
Axiom proof_of_quicksort_intervals_range_partial_solve_wit_2 : quicksort_intervals_range_partial_solve_wit_2.
Axiom proof_of_quicksort_intervals_range_partial_solve_wit_3 : quicksort_intervals_range_partial_solve_wit_3.
Axiom proof_of_quicksort_intervals_safety_wit_1 : quicksort_intervals_safety_wit_1.
Axiom proof_of_quicksort_intervals_safety_wit_2 : quicksort_intervals_safety_wit_2.
Axiom proof_of_quicksort_intervals_safety_wit_3 : quicksort_intervals_safety_wit_3.
Axiom proof_of_quicksort_intervals_return_wit_1 : quicksort_intervals_return_wit_1.
Axiom proof_of_quicksort_intervals_partial_solve_wit_1 : quicksort_intervals_partial_solve_wit_1.
Axiom proof_of_eraseOverlapIntervals_safety_wit_1 : eraseOverlapIntervals_safety_wit_1.
Axiom proof_of_eraseOverlapIntervals_safety_wit_2 : eraseOverlapIntervals_safety_wit_2.
Axiom proof_of_eraseOverlapIntervals_safety_wit_3 : eraseOverlapIntervals_safety_wit_3.
Axiom proof_of_eraseOverlapIntervals_safety_wit_4 : eraseOverlapIntervals_safety_wit_4.
Axiom proof_of_eraseOverlapIntervals_safety_wit_5 : eraseOverlapIntervals_safety_wit_5.
Axiom proof_of_eraseOverlapIntervals_safety_wit_6 : eraseOverlapIntervals_safety_wit_6.
Axiom proof_of_eraseOverlapIntervals_safety_wit_7 : eraseOverlapIntervals_safety_wit_7.
Axiom proof_of_eraseOverlapIntervals_safety_wit_8 : eraseOverlapIntervals_safety_wit_8.
Axiom proof_of_eraseOverlapIntervals_safety_wit_9 : eraseOverlapIntervals_safety_wit_9.
Axiom proof_of_eraseOverlapIntervals_safety_wit_10 : eraseOverlapIntervals_safety_wit_10.
Axiom proof_of_eraseOverlapIntervals_safety_wit_11 : eraseOverlapIntervals_safety_wit_11.
Axiom proof_of_eraseOverlapIntervals_safety_wit_12 : eraseOverlapIntervals_safety_wit_12.
Axiom proof_of_eraseOverlapIntervals_entail_wit_1 : eraseOverlapIntervals_entail_wit_1.
Axiom proof_of_eraseOverlapIntervals_entail_wit_2_1 : eraseOverlapIntervals_entail_wit_2_1.
Axiom proof_of_eraseOverlapIntervals_entail_wit_2_2 : eraseOverlapIntervals_entail_wit_2_2.
Axiom proof_of_eraseOverlapIntervals_return_wit_1 : eraseOverlapIntervals_return_wit_1.
Axiom proof_of_eraseOverlapIntervals_return_wit_2 : eraseOverlapIntervals_return_wit_2.
Axiom proof_of_eraseOverlapIntervals_partial_solve_wit_1 : eraseOverlapIntervals_partial_solve_wit_1.
Axiom proof_of_eraseOverlapIntervals_partial_solve_wit_2 : eraseOverlapIntervals_partial_solve_wit_2.
Axiom proof_of_eraseOverlapIntervals_partial_solve_wit_3 : eraseOverlapIntervals_partial_solve_wit_3.
Axiom proof_of_eraseOverlapIntervals_partial_solve_wit_4 : eraseOverlapIntervals_partial_solve_wit_4.

End VC_Correct.
