From SimpleC.Verification Require Import VCPrelude.
From SimpleC.CoreLang Require Import CTypes.
Import SimpleCtypeNotations.
From SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals Require Export non_overlapping_intervals_c_program.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.non_overlapping_intervals.non_overlapping_intervals_lib.
Module Export ProgramPredicates := non_overlapping_intervals_c_program.RecordPredicates(naive_C_Rules).
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope list_scope.
Local Open Scope sac_scope.
Module Specs.
Module eraseOverlapIntervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End eraseOverlapIntervals.
Module quicksort_intervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End quicksort_intervals.
Module quicksort_intervals_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End quicksort_intervals_range.
Module partition_intervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End partition_intervals.
Module swap_intervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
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
End WithCEnv.
End swap_intervals.
End Specs.

Module FnPtrSpec.
Module eraseOverlapIntervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "eraseOverlapIntervals" ) ) Specs.eraseOverlapIntervals.default.
End WithCEnv.
End eraseOverlapIntervals.
Module quicksort_intervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_intervals" ) ) Specs.quicksort_intervals.default.
End WithCEnv.
End quicksort_intervals.
Module quicksort_intervals_range.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort_intervals_range" ) ) Specs.quicksort_intervals_range.default.
End WithCEnv.
End quicksort_intervals_range.
Module partition_intervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "partition_intervals" ) ) Specs.partition_intervals.default.
End WithCEnv.
End partition_intervals.
Module swap_intervals.
Section WithCEnv.
Context {CEnv : CNotation.CEnv}.
Definition default : Assertion :=
  func_ptr_spec ( &( "swap_intervals" ) ) Specs.swap_intervals.default.
End WithCEnv.
End swap_intervals.
End FnPtrSpec.

Section NamedFunctionSpecs.
Context {CEnv : CNotation.CEnv}.
End NamedFunctionSpecs.
