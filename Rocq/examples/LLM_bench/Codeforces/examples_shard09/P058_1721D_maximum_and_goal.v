From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P058_1721D_maximum_and_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32;  * u32;  * u32], u32)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
HoareFun ([ * u32;  * u32; i32;  * u32;  * u32], u32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as ka), (_ as kb))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824))) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )))
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as ka), (_ as kb))))) retval =>
  (“ (Spec left right retval ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )))
  F.
End solver.
Module feasible.
Definition default : naive_C_Rules.Spec ([ * u32;  * u32; i32; u32;  * u32;  * u32], i32)%ctype :=
  fun F =>
ALL (left: (@list Z)),
ALL (right: (@list Z)),
HoareFun ([ * u32;  * u32; i32; u32;  * u32;  * u32], i32)%ctype
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as mask), ((_ as ka), (_ as kb)))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )))
  (fun '((_ as a), ((_ as b), ((_ as n), ((_ as mask), ((_ as ka), (_ as kb)))))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((retval = 1) -> (MaskFeasible left right mask )) ”
  &&  “ ((retval = 0) -> ~((MaskFeasible left right mask ))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )))
  F.
End feasible.
Module quicksort.
Definition default : naive_C_Rules.Spec ([ * u32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * u32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  (UIntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (UIntArray.full arr n l1 )))
  F.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module feasible.
Definition default : Assertion :=
  func_ptr_spec ( &( "feasible" ) ) Specs.feasible.default.
End feasible.
Module quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End quicksort.
End FnPtrSpec.

(*----- Function feasible -----*)

Definition feasible_safety_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_next: (@list Z)) (kb_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1 ) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ka_next )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.seg kb 0 (i + 1 ) kb_next )
  **  (UIntArray.undef_seg kb (i + 1 ) n )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition feasible_safety_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_next: (@list Z)) (kb_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1 ) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ka_next )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.seg kb 0 (i + 1 ) kb_next )
  **  (UIntArray.undef_seg kb (i + 1 ) n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH10 : (Permutation ka_values sorted_ka )) (PreH11 : (Permutation kb_values sorted_kb )) (PreH12 : (mono_nondec sorted_ka )) (PreH13 : (mono_nondec sorted_kb )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) <> (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition feasible_safety_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_safety_wit_7 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) = (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition feasible_safety_wit_8 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) = (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "mask" ) )) # UInt  |-> mask)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition feasible_entail_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  EX (ka_values: (@list Z))  (kb_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values 0 ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 0 ka_values )
  **  (UIntArray.undef_seg ka 0 n )
  **  (UIntArray.seg kb 0 0 kb_values )
  **  (UIntArray.undef_seg kb 0 n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))),
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask (@nil Z) (@nil Z) 0 ) ”
  &&  emp
).

Definition feasible_entail_wit_1_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))),
  (MaskedBuffersPrefix left right mask (@nil Z) (@nil Z) 0 )
.

Definition feasible_entail_wit_2 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (UIntArray.seg kb 0 (i + 1 ) ((@app Z) (kb_values) (((@cons Z) ((Z.land (Z.lnot (Znth i right 0)) mask)) ((@nil Z))))) )
  **  (UIntArray.undef_seg kb (i + 1 ) n )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.full a n left )
|--
  EX (ka_next: (@list Z))  (kb_next: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1 ) ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ka_next )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.seg kb 0 (i + 1 ) kb_next )
  **  (UIntArray.undef_seg kb (i + 1 ) n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) ((@app Z) (kb_values) (((@cons Z) ((Z.land (Z.lnot (Znth i right 0)) mask)) ((@nil Z))))) (i + 1 ) ) ”
  &&  emp
).

Definition feasible_entail_wit_2_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (MaskedBuffersPrefix left right mask ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) ((@app Z) (kb_values) (((@cons Z) ((Z.land (Z.lnot (Znth i right 0)) mask)) ((@nil Z))))) (i + 1 ) )
.

Definition feasible_entail_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_next: (@list Z)) (kb_next: (@list Z)) (i: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (MaskedBuffersPrefix left right mask ka_next kb_next (i + 1 ) )),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ka_next )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.seg kb 0 (i + 1 ) kb_next )
  **  (UIntArray.undef_seg kb (i + 1 ) n )
|--
  EX (ka_values: (@list Z))  (kb_values: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values (i + 1 ) ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ka_values )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.seg kb 0 (i + 1 ) kb_values )
  **  (UIntArray.undef_seg kb (i + 1 ) n )
.

Definition feasible_entail_wit_4 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 i ka_values )
  **  (UIntArray.undef_seg ka i n )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n ka_values_2 )
  **  (UIntArray.full kb n kb_values_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  TT && emp 
|--
  “ (MaskedBuffersPrefix left right mask ka_values kb_values n ) ”
  &&  emp
).

Definition feasible_entail_wit_4_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (MaskedBuffersPrefix left right mask ka_values kb_values n )
.

Definition feasible_entail_wit_5 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation kb_values l1_2 )) (PreH2 : (mono_nondec l1_2 )) (PreH3 : (Permutation ka_values l1 )) (PreH4 : (mono_nondec l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (((@Zlength Z) (right)) = n)) (PreH9 : (0 <= mask)) (PreH10 : (mask < 1073741824)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )),
  (UIntArray.full kb n l1_2 )
  **  (UIntArray.full ka n l1 )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z))  (sorted_ka: (@list Z))  (sorted_kb: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n ) ”
  &&  “ (Permutation ka_values_2 sorted_ka ) ”
  &&  “ (Permutation kb_values_2 sorted_kb ) ”
  &&  “ (mono_nondec sorted_ka ) ”
  &&  “ (mono_nondec sorted_kb ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (Permutation kb_values l1_2 )) (PreH2 : (mono_nondec l1_2 )) (PreH3 : (Permutation ka_values l1 )) (PreH4 : (mono_nondec l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100000)) (PreH7 : (n = ((@Zlength Z) (left)))) (PreH8 : (((@Zlength Z) (right)) = n)) (PreH9 : (0 <= mask)) (PreH10 : (mask < 1073741824)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )),
  TT && emp 
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z)) ,
  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Z) (left)) ) ”
  &&  “ (Permutation ka_values_2 l1 ) ”
  &&  “ (Permutation kb_values_2 l1_2 ) ”
  &&  emp
).

Definition feasible_entail_wit_6 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH10 : (Permutation ka_values sorted_ka )) (PreH11 : (Permutation kb_values sorted_kb )) (PreH12 : (mono_nondec sorted_ka )) (PreH13 : (mono_nondec sorted_kb )),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z))  (sorted_ka_2: (@list Z))  (sorted_kb_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n ) ”
  &&  “ (Permutation ka_values_2 sorted_ka_2 ) ”
  &&  “ (Permutation kb_values_2 sorted_kb_2 ) ”
  &&  “ (mono_nondec sorted_ka_2 ) ”
  &&  “ (mono_nondec sorted_kb_2 ) ”
  &&  “ (((@sublist Z) (0) (0) (sorted_ka_2)) = ((@sublist Z) (0) (0) (sorted_kb_2))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka_2 )
  **  (UIntArray.full kb n sorted_kb_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH10 : (Permutation ka_values sorted_ka )) (PreH11 : (Permutation kb_values sorted_kb )) (PreH12 : (mono_nondec sorted_ka )) (PreH13 : (mono_nondec sorted_kb )),
  TT && emp 
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= ((@Zlength Z) (left))) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Z) (left)) ) ”
  &&  “ (Permutation ka_values_2 sorted_ka ) ”
  &&  “ (Permutation kb_values_2 sorted_kb ) ”
  &&  “ (((@sublist Z) (0) (0) (sorted_ka)) = ((@sublist Z) (0) (0) (sorted_kb))) ”
  &&  emp
).

Definition feasible_entail_wit_7 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) = (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z))  (sorted_ka_2: (@list Z))  (sorted_kb_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 n ) ”
  &&  “ (Permutation ka_values_2 sorted_ka_2 ) ”
  &&  “ (Permutation kb_values_2 sorted_kb_2 ) ”
  &&  “ (mono_nondec sorted_ka_2 ) ”
  &&  “ (mono_nondec sorted_kb_2 ) ”
  &&  “ (((@sublist Z) (0) ((i + 1 )) (sorted_ka_2)) = ((@sublist Z) (0) ((i + 1 )) (sorted_kb_2))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka_2 )
  **  (UIntArray.full kb n sorted_kb_2 )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) = (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  TT && emp 
|--
  EX (ka_values_2: (@list Z))  (kb_values_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= ((@Zlength Z) (left))) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values_2 kb_values_2 ((@Zlength Z) (left)) ) ”
  &&  “ (Permutation ka_values_2 sorted_ka ) ”
  &&  “ (Permutation kb_values_2 sorted_kb ) ”
  &&  “ (((@sublist Z) (0) ((i + 1 )) (sorted_ka)) = ((@sublist Z) (0) ((i + 1 )) (sorted_kb))) ”
  &&  emp
).

Definition feasible_return_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ ((1 = 1) -> (MaskFeasible left right mask )) ”
  &&  “ ((1 = 0) -> ~((MaskFeasible left right mask ))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ ((1 = 1) -> (MaskFeasible left right mask )) ”
  &&  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
).

Definition feasible_return_wit_1_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ ((1 = 1) -> (MaskFeasible left right mask )) ”
.

Definition feasible_return_wit_1_split_goal_spatial :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
.

Definition feasible_return_wit_2 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) <> (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ ((0 = 1) -> (MaskFeasible left right mask )) ”
  &&  “ ((0 = 0) -> ~((MaskFeasible left right mask ))) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) <> (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
|--
  “ ((0 = 0) -> ~((MaskFeasible left right mask ))) ”
  &&  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
).

Definition feasible_return_wit_2_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) <> (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
|--
  “ ((0 = 0) -> ~((MaskFeasible left right mask ))) ”
.

Definition feasible_return_wit_2_split_goal_spatial :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : ((Znth i sorted_ka 0) <> (Znth i sorted_kb 0))) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH14 : (Permutation ka_values sorted_ka )) (PreH15 : (Permutation kb_values sorted_kb )) (PreH16 : (mono_nondec sorted_ka )) (PreH17 : (mono_nondec sorted_kb )) (PreH18 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full kb n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
|--
  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
.

Definition feasible_partial_solve_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 i ka_values )
  **  (UIntArray.undef_seg ka i n )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values i ) ”
  &&  (((a + (i * sizeof(UINT)))) # UInt  |-> (Znth i left 0))
  **  (UIntArray.missing_i a i 0 n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 i ka_values )
  **  (UIntArray.undef_seg ka i n )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
.

Definition feasible_partial_solve_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 i ka_values )
  **  (UIntArray.undef_seg ka i n )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values i ) ”
  &&  (((ka + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 i ka_values )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
.

Definition feasible_partial_solve_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (UIntArray.seg ka 0 (i + 1 ) ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values i ) ”
  &&  (((b + (i * sizeof(UINT)))) # UInt  |-> (Znth i right 0))
  **  (UIntArray.missing_i b i 0 n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.full a n left )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
.

Definition feasible_partial_solve_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values i )),
  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.full a n left )
  **  (UIntArray.seg kb 0 i kb_values )
  **  (UIntArray.undef_seg kb i n )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values i ) ”
  &&  (((kb + (i * sizeof(UINT)))) # UInt  |->_)
  **  (UIntArray.undef_seg kb (i + 1 ) n )
  **  (UIntArray.full b n right )
  **  (UIntArray.seg ka 0 (i + 1 ) ((@app Z) (ka_values) (((@cons Z) ((Z.land (Znth i left 0) mask)) ((@nil Z))))) )
  **  (UIntArray.undef_seg ka (i + 1 ) n )
  **  (UIntArray.full a n left )
  **  (UIntArray.seg kb 0 i kb_values )
.

Definition feasible_partial_solve_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z))  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : (0 <= mask)) (PreH6 : (mask < 1073741824)) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH9 : (MaskedBuffersPrefix left right mask ka_values kb_values n )),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n ka_values )
  **  (UIntArray.full kb n kb_values )
|--
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values n ) ”
  &&  (UIntArray.full ka n ka_values )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full kb n kb_values )
.

Definition feasible_partial_solve_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (l1: (@list Z))  (PreH1 : (Permutation ka_values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= n)) (PreH4 : (n <= 100000)) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)) (PreH7 : (0 <= mask)) (PreH8 : (mask < 1073741824)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH11 : (MaskedBuffersPrefix left right mask ka_values kb_values n )),
  (UIntArray.full ka n l1 )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full kb n kb_values )
|--
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (Permutation ka_values l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values n ) ”
  &&  (UIntArray.full kb n kb_values )
  **  (UIntArray.full ka n l1 )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
.

Definition feasible_partial_solve_wit_7 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values n ) ”
  &&  “ (Permutation ka_values sorted_ka ) ”
  &&  “ (Permutation kb_values sorted_kb ) ”
  &&  “ (mono_nondec sorted_ka ) ”
  &&  “ (mono_nondec sorted_kb ) ”
  &&  “ (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb))) ”
  &&  (((ka + (i * sizeof(UINT)))) # UInt  |-> (Znth i sorted_ka 0))
  **  (UIntArray.missing_i ka i 0 n sorted_ka )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full kb n sorted_kb )
.

Definition feasible_partial_solve_wit_8 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (mask: Z) (ka: Z) (kb: Z) (ka_values: (@list Z)) (kb_values: (@list Z)) (sorted_ka: (@list Z)) (sorted_kb: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : (0 <= mask)) (PreH7 : (mask < 1073741824)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (MaskedBuffersPrefix left right mask ka_values kb_values n )) (PreH13 : (Permutation ka_values sorted_ka )) (PreH14 : (Permutation kb_values sorted_kb )) (PreH15 : (mono_nondec sorted_ka )) (PreH16 : (mono_nondec sorted_kb )) (PreH17 : (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb)))),
  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full kb n sorted_kb )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= mask) ”
  &&  “ (mask < 1073741824) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (MaskedBuffersPrefix left right mask ka_values kb_values n ) ”
  &&  “ (Permutation ka_values sorted_ka ) ”
  &&  “ (Permutation kb_values sorted_kb ) ”
  &&  “ (mono_nondec sorted_ka ) ”
  &&  “ (mono_nondec sorted_kb ) ”
  &&  “ (((@sublist Z) (0) (i) (sorted_ka)) = ((@sublist Z) (0) (i) (sorted_kb))) ”
  &&  (((kb + (i * sizeof(UINT)))) # UInt  |-> (Znth i sorted_kb 0))
  **  (UIntArray.missing_i kb i 0 n sorted_kb )
  **  (UIntArray.full ka n sorted_ka )
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)),
  ((( &( "ans" ) )) # UInt  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)),
  ((( &( "bit" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # UInt  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (29 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 29) ”
.

Definition solver_safety_wit_3 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH7 : ((-1) <= bit)) (PreH8 : (bit <= 29)) (PreH9 : (0 <= ans)) (PreH10 : (ans < 1073741824)) (PreH11 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH12 : (0 <= bit)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : (n = ((@Zlength Z) (left)))) (PreH4 : (((@Zlength Z) (right)) = n)) (PreH5 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH7 : ((-1) <= bit)) (PreH8 : (bit <= 29)) (PreH9 : (0 <= ans)) (PreH10 : (ans < 1073741824)) (PreH11 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH12 : (bit = (-1))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (bit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (0 <= bit)),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ False ”
.

Definition solver_safety_wit_6 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (bit >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (bit = (-1))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
|--
  “ False ”
.

Definition solver_safety_wit_7 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (bit >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (0 <= bit)),
  ((( &( "cand" ) )) # UInt  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (bit <= 31) ”
  &&  “ (0 <= bit) ”
.

Definition solver_safety_wit_8 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ))) (PreH4 : ((retval = 0) -> ~((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) )))) (PreH5 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= 0)) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= 0)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Z) (left)))) (PreH17 : (((@Zlength Z) (right)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : (0 <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH25 : (0 <= bit)) (PreH26 : (retval <> 0)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))
|--
  “ ((bit - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit - 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ))) (PreH4 : ((retval = 0) -> ~((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) )))) (PreH5 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= 0)) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= 0)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Z) (left)))) (PreH17 : (((@Zlength Z) (right)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : (0 <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH25 : (0 <= bit)) (PreH26 : (retval <> 0)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ))) (PreH4 : ((retval = 0) -> ~((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) )))) (PreH5 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= 0)) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= 0)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Z) (left)))) (PreH17 : (((@Zlength Z) (right)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : (0 <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH25 : (0 <= bit)) (PreH26 : (retval = 0)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
|--
  “ ((bit - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (bit - 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ))) (PreH4 : ((retval = 0) -> ~((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) )))) (PreH5 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= 0)) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= 0)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Z) (left)))) (PreH17 : (((@Zlength Z) (right)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : (0 <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH25 : (0 <= bit)) (PreH26 : (retval = 0)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= 29) ”
  &&  “ (29 <= 29) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right 29 0 ) ”
  &&  “ (0 <= 29) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)),
  TT && emp 
|--
  “ (GreedyMaskPrefixOptimal left right 29 0 ) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100000)) (PreH3 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824)))) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824)))) (PreH5 : (n = ((@Zlength Z) (left)))) (PreH6 : (((@Zlength Z) (right)) = n)),
  (GreedyMaskPrefixOptimal left right 29 0 )
.

Definition solver_entail_wit_2 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (bit >= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (0 <= bit)),
  ((( &( "cand" ) )) # UInt  |-> (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ”
  &&  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  “ (ans <= UINT_MAX) ”
  &&  “ (ans >= 0) ”
  &&  “ (bit <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (bit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= bit) ”
  &&  “ (bit <= 29) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right bit ans ) ”
  &&  “ (0 <= bit) ”
  &&  ((( &( "cand" ) )) # UInt  |-> (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "b" ) )) # Ptr  |-> b)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "ka" ) )) # Ptr  |-> ka)
  **  ((( &( "kb" ) )) # Ptr  |-> kb)
  **  ((( &( "bit" ) )) # Int  |-> bit)
  **  ((( &( "ans" ) )) # UInt  |-> ans)
  **  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (bit: Z) (ans: Z)  (PreH1 : (ans <= UINT_MAX)) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) <= UINT_MAX)) (PreH3 : (ans >= 0)) (PreH4 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) >= 0)) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Z) (left)))) (PreH13 : (((@Zlength Z) (right)) = n)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : (0 <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH21 : (0 <= bit)),
  TT && emp 
|--
  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (bit: Z) (ans: Z)  (PreH1 : (ans <= UINT_MAX)) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) <= UINT_MAX)) (PreH3 : (ans >= 0)) (PreH4 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) >= 0)) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Z) (left)))) (PreH13 : (((@Zlength Z) (right)) = n)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : (0 <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH21 : (0 <= bit)),
  ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)
.

Definition solver_entail_wit_3_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ))) (PreH4 : ((retval = 0) -> ~((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) )))) (PreH5 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= 0)) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= 0)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Z) (left)))) (PreH17 : (((@Zlength Z) (right)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : (0 <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH25 : (0 <= bit)) (PreH26 : (retval <> 0)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) <= 29) ”
  &&  “ (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ”
  &&  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right (bit - 1 ) (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ) ”
  &&  “ (0 <= (bit - 1 )) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) <= 29) ”
  &&  “ (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ”
  &&  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right (bit - 1 ) (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ) ”
  &&  “ ((bit - 1 ) = (-1)) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n ))
.

Definition solver_entail_wit_3_2 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= 1)) (PreH3 : ((retval = 1) -> (MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) ))) (PreH4 : ((retval = 0) -> ~((MaskFeasible left right (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) )))) (PreH5 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH6 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH7 : (ans <= UINT_MAX)) (PreH8 : (ans >= 0)) (PreH9 : (bit <= INT_MAX)) (PreH10 : (n <= INT_MAX)) (PreH11 : (bit >= INT_MIN)) (PreH12 : (n >= INT_MIN)) (PreH13 : (bit >= 0)) (PreH14 : (1 <= n)) (PreH15 : (n <= 100000)) (PreH16 : (n = ((@Zlength Z) (left)))) (PreH17 : (((@Zlength Z) (right)) = n)) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH20 : ((-1) <= bit)) (PreH21 : (bit <= 29)) (PreH22 : (0 <= ans)) (PreH23 : (ans < 1073741824)) (PreH24 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH25 : (0 <= bit)) (PreH26 : (retval = 0)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
|--
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) <= 29) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right (bit - 1 ) ans ) ”
  &&  “ (0 <= (bit - 1 )) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n ))
  ||
  (“ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= (bit - 1 )) ”
  &&  “ ((bit - 1 ) <= 29) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right (bit - 1 ) ans ) ”
  &&  “ ((bit - 1 ) = (-1)) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n ))
.

Definition solver_return_wit_1 :=
(
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (bit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (bit = (-1))),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
|--
  “ (Spec left right ans ) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.full_shape ka n )
  **  (UIntArray.full_shape kb n )
) \/
(
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (bit: Z) (ans: Z)  (PreH1 : (bit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (bit = (-1))),
  TT && emp 
|--
  “ (Spec left right ans ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (left: (@list Z)) (right: (@list Z)) (n: Z) (bit: Z) (ans: Z)  (PreH1 : (bit < 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100000)) (PreH4 : (n = ((@Zlength Z) (left)))) (PreH5 : (((@Zlength Z) (right)) = n)) (PreH6 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH8 : ((-1) <= bit)) (PreH9 : (bit <= 29)) (PreH10 : (0 <= ans)) (PreH11 : (ans < 1073741824)) (PreH12 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH13 : (bit = (-1))),
  (Spec left right ans )
.

Definition solver_partial_solve_wit_1 :=
forall (left: (@list Z)) (right: (@list Z)) (a: Z) (b: Z) (n: Z) (ka: Z) (kb: Z) (bit: Z) (ans: Z)  (PreH1 : (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))))) (PreH2 : ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824)) (PreH3 : (ans <= UINT_MAX)) (PreH4 : (ans >= 0)) (PreH5 : (bit <= INT_MAX)) (PreH6 : (n <= INT_MAX)) (PreH7 : (bit >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (bit >= 0)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100000)) (PreH12 : (n = ((@Zlength Z) (left)))) (PreH13 : (((@Zlength Z) (right)) = n)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824)))) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824)))) (PreH16 : ((-1) <= bit)) (PreH17 : (bit <= 29)) (PreH18 : (0 <= ans)) (PreH19 : (ans < 1073741824)) (PreH20 : (GreedyMaskPrefixOptimal left right bit ans )) (PreH21 : (0 <= bit)),
  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ”
  &&  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i left 0)) /\ ((Znth i left 0) < 1073741824))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((0 <= (Znth i right 0)) /\ ((Znth i right 0) < 1073741824))) ”
  &&  “ (0 <= (Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32)))) ”
  &&  “ ((Z.lor ans (unsigned_last_nbits ((Z.shiftl 1 bit)) (32))) < 1073741824) ”
  &&  “ (ans <= UINT_MAX) ”
  &&  “ (ans >= 0) ”
  &&  “ (bit <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (bit >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (bit >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100000) ”
  &&  “ (n = ((@Zlength Z) (left))) ”
  &&  “ (((@Zlength Z) (right)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j left 0)) /\ ((Znth j left 0) < 1073741824))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((0 <= (Znth j right 0)) /\ ((Znth j right 0) < 1073741824))) ”
  &&  “ ((-1) <= bit) ”
  &&  “ (bit <= 29) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans < 1073741824) ”
  &&  “ (GreedyMaskPrefixOptimal left right bit ans ) ”
  &&  “ (0 <= bit) ”
  &&  (UIntArray.full a n left )
  **  (UIntArray.full b n right )
  **  (UIntArray.undef_full ka n )
  **  (UIntArray.undef_full kb n )
.

Module Type VC_Correct.


Axiom proof_of_feasible_safety_wit_1 : feasible_safety_wit_1.
Axiom proof_of_feasible_safety_wit_2 : feasible_safety_wit_2.
Axiom proof_of_feasible_safety_wit_3 : feasible_safety_wit_3.
Axiom proof_of_feasible_safety_wit_4 : feasible_safety_wit_4.
Axiom proof_of_feasible_safety_wit_5 : feasible_safety_wit_5.
Axiom proof_of_feasible_safety_wit_6 : feasible_safety_wit_6.
Axiom proof_of_feasible_safety_wit_7 : feasible_safety_wit_7.
Axiom proof_of_feasible_safety_wit_8 : feasible_safety_wit_8.
Axiom proof_of_feasible_entail_wit_1 : feasible_entail_wit_1.
Axiom proof_of_feasible_entail_wit_2 : feasible_entail_wit_2.
Axiom proof_of_feasible_entail_wit_3 : feasible_entail_wit_3.
Axiom proof_of_feasible_entail_wit_4 : feasible_entail_wit_4.
Axiom proof_of_feasible_entail_wit_5 : feasible_entail_wit_5.
Axiom proof_of_feasible_entail_wit_6 : feasible_entail_wit_6.
Axiom proof_of_feasible_entail_wit_7 : feasible_entail_wit_7.
Axiom proof_of_feasible_return_wit_1 : feasible_return_wit_1.
Axiom proof_of_feasible_return_wit_2 : feasible_return_wit_2.
Axiom proof_of_feasible_partial_solve_wit_1 : feasible_partial_solve_wit_1.
Axiom proof_of_feasible_partial_solve_wit_2 : feasible_partial_solve_wit_2.
Axiom proof_of_feasible_partial_solve_wit_3 : feasible_partial_solve_wit_3.
Axiom proof_of_feasible_partial_solve_wit_4 : feasible_partial_solve_wit_4.
Axiom proof_of_feasible_partial_solve_wit_5 : feasible_partial_solve_wit_5.
Axiom proof_of_feasible_partial_solve_wit_6 : feasible_partial_solve_wit_6.
Axiom proof_of_feasible_partial_solve_wit_7 : feasible_partial_solve_wit_7.
Axiom proof_of_feasible_partial_solve_wit_8 : feasible_partial_solve_wit_8.
Axiom proof_of_solver_safety_wit_1 : solver_safety_wit_1.
Axiom proof_of_solver_safety_wit_2 : solver_safety_wit_2.
Axiom proof_of_solver_safety_wit_3 : solver_safety_wit_3.
Axiom proof_of_solver_safety_wit_4 : solver_safety_wit_4.
Axiom proof_of_solver_safety_wit_5 : solver_safety_wit_5.
Axiom proof_of_solver_safety_wit_6 : solver_safety_wit_6.
Axiom proof_of_solver_safety_wit_7 : solver_safety_wit_7.
Axiom proof_of_solver_safety_wit_8 : solver_safety_wit_8.
Axiom proof_of_solver_safety_wit_9 : solver_safety_wit_9.
Axiom proof_of_solver_safety_wit_10 : solver_safety_wit_10.
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.

End VC_Correct.
