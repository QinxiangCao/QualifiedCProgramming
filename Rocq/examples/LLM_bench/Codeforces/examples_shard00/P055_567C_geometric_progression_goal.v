From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32; i64], i64)%ctype
  (fun '((_ as input), ((_ as n), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full input n values )))
  (fun '((_ as input), ((_ as n), (_ as k))) retval =>
  (“ (Spec k values retval ) ”
  &&  (Int64Array.full input n values )))
  F.
End solver.
Module lower_bound_ll.
Definition default : naive_C_Rules.Spec ([ * i64; i32; i64], i32)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i64; i32; i64], i32)%ctype
  (fun '((_ as a), ((_ as n), (_ as x))) =>
  (“ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (increasing values ) ”
  &&  (Int64Array.seg a 0 n values )))
  (fun '((_ as a), ((_ as n), (_ as x))) retval =>
  (“ (0 <= retval) ”
  &&  “ (retval <= n) ”
  &&  “ (LowerBoundResult values x retval ) ”
  &&  (Int64Array.seg a 0 n values )))
  F.
End lower_bound_ll.
Module cmp_ll.
Definition default : naive_C_Rules.Spec ([ * void;  * void], i32)%ctype :=
  fun F =>
ALL (vx: Z),
ALL (vy: Z),
HoareFun ([ * void;  * void], i32)%ctype
  (fun '((_ as x), (_ as y)) =>
  (((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)))
  (fun '((_ as x), (_ as y)) retval =>
  (“ (CompareResult vx vy retval ) ”
  &&  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)))
  F.
End cmp_ll.
Module free.
Definition free_int64 : naive_C_Rules.Spec ([ * void], void)%ctype :=
  fun F =>
HoareFun ([ * void], void)%ctype
  (fun ptr =>
  (EX (values: (@list Z))  (cap: Z) ,
  (Int64Array.full ptr cap values )))
  (fun ptr (_ : unit) =>
  (TT && emp ))
  F.
End free.
Module qsort.
Definition qsort_int64 : naive_C_Rules.Spec ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i64; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  (Int64Array.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  (Int64Array.full base nmemb sorted )))
  F.
End qsort.
Module calloc.
Definition calloc_int64 : naive_C_Rules.Spec ([u32; u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32; u32],  * void)%ctype
  (fun '((_ as nmemb), (_ as size)) =>
  (“ (0 <= cap) ”
  &&  “ (nmemb = cap) ”
  &&  “ (size = sizeof(INT64)) ”
  &&  emp))
  (fun '((_ as nmemb), (_ as size)) retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.full retval cap ((@repeat_Z Z) (0) (cap)) )))
  F.
End calloc.
Module malloc.
Definition malloc_int64 : naive_C_Rules.Spec ([u32],  * void)%ctype :=
  fun F =>
ALL (cap: Z),
HoareFun ([u32],  * void)%ctype
  (fun size =>
  (“ (0 <= cap) ”
  &&  “ (size = (cap * sizeof(INT64) )) ”
  &&  emp))
  (fun size retval =>
  (“ (retval <> 0) ”
  &&  (Int64Array.undef_full retval cap )))
  F.
End malloc.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module lower_bound_ll.
Definition default : Assertion :=
  func_ptr_spec ( &( "lower_bound_ll" ) ) Specs.lower_bound_ll.default.
End lower_bound_ll.
Module cmp_ll.
Definition default : Assertion :=
  func_ptr_spec ( &( "cmp_ll" ) ) Specs.cmp_ll.default.
End cmp_ll.
Module free.
Definition free_int64 : Assertion :=
  func_ptr_spec ( &( "free" ) ) Specs.free.free_int64.
End free.
Module qsort.
Definition qsort_int64 : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.qsort_int64.
End qsort.
Module calloc.
Definition calloc_int64 : Assertion :=
  func_ptr_spec ( &( "calloc" ) ) Specs.calloc.calloc_int64.
End calloc.
Module malloc.
Definition malloc_int64 : Assertion :=
  func_ptr_spec ( &( "malloc" ) ) Specs.malloc.malloc_int64.
End malloc.
End FnPtrSpec.

(*----- Function cmp_ll -----*)

Definition cmp_ll_safety_wit_1 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  ((( &( "b" ) )) # Int64  |-> vy)
  **  ((( &( "a" ) )) # Int64  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ ((1 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - 0 )) ”
.

Definition cmp_ll_safety_wit_2 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  ((( &( "b" ) )) # Int64  |-> vy)
  **  ((( &( "a" ) )) # Int64  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ ((0 - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 1 )) ”
.

Definition cmp_ll_safety_wit_3 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  ((( &( "b" ) )) # Int64  |-> vy)
  **  ((( &( "a" ) )) # Int64  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ ((0 - 0 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 - 0 )) ”
.

Definition cmp_ll_safety_wit_4 :=
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx > vy)),
  ((( &( "b" ) )) # Int64  |-> vy)
  **  ((( &( "a" ) )) # Int64  |-> vx)
  **  ((( &( "x" ) )) # Ptr  |-> x)
  **  ((( &( "y" ) )) # Ptr  |-> y)
  **  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ False ”
.

Definition cmp_ll_return_wit_1 :=
(
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ (CompareResult vx vy (0 - 0 ) ) ”
  &&  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
) \/
(
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  TT && emp 
|--
  “ (CompareResult vx vy (0 - 0 ) ) ”
  &&  emp
).

Definition cmp_ll_return_wit_1_split_goal_1 :=
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx <= vy)),
  (CompareResult vx vy (0 - 0 ) )
.

Definition cmp_ll_return_wit_2 :=
(
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ (CompareResult vx vy (0 - 1 ) ) ”
  &&  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
) \/
(
forall (vx: Z) (vy: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  TT && emp 
|--
  “ (CompareResult vx vy (0 - 1 ) ) ”
  &&  emp
).

Definition cmp_ll_return_wit_2_split_goal_1 :=
forall (vx: Z) (vy: Z)  (PreH1 : (vx < vy)) (PreH2 : (vx <= vy)),
  (CompareResult vx vy (0 - 1 ) )
.

Definition cmp_ll_return_wit_3 :=
(
forall (vx: Z) (vy: Z) (x: Z) (y: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
|--
  “ (CompareResult vx vy (1 - 0 ) ) ”
  &&  ((x) # Int64  |-> vx)
  **  ((y) # Int64  |-> vy)
) \/
(
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  TT && emp 
|--
  “ (CompareResult vx vy (1 - 0 ) ) ”
  &&  emp
).

Definition cmp_ll_return_wit_3_split_goal_1 :=
forall (vx: Z) (vy: Z)  (PreH1 : (vx >= vy)) (PreH2 : (vx > vy)),
  (CompareResult vx vy (1 - 0 ) )
.

(*----- Function lower_bound_ll -----*)

Definition lower_bound_ll_safety_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values )),
  ((( &( "l" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  (Int64Array.seg a 0 n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition lower_bound_ll_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (Int64Array.seg a 0 n values )
|--
  “ (((l + r ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition lower_bound_ll_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (Int64Array.seg a 0 n values )
|--
  “ ((l + r ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (l + r )) ”
.

Definition lower_bound_ll_safety_wit_4 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  ((( &( "m" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (Int64Array.seg a 0 n values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition lower_bound_ll_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) < x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (Int64Array.seg a 0 n values )
  **  ((( &( "m" ) )) # Int  |-> ((l + r ) ÷ 2 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ ((((l + r ) ÷ 2 ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((l + r ) ÷ 2 ) + 1 )) ”
.

Definition lower_bound_ll_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) < x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (Int64Array.seg a 0 n values )
  **  ((( &( "m" ) )) # Int  |-> ((l + r ) ÷ 2 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition lower_bound_ll_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values )),
  (Int64Array.seg a 0 n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= n) ”
  &&  “ (increasing values ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((Znth i values 0) < x)) ”
  &&  “ forall (i : Z), (((n <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  (Int64Array.seg a 0 n values )
) \/
(
forall (values: (@list Z)) (n: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values )),
  TT && emp 
|--
  “ forall (i : Z), (((n <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((Znth i values 0) < x)) ”
  &&  emp
).

Definition lower_bound_ll_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values )),
  forall (i : Z), (((n <= i) /\ (i < n)) -> (x <= (Znth i values 0)))
.

Definition lower_bound_ll_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (x: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (0 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (increasing values )),
  forall (i : Z), (((0 <= i) /\ (i < 0)) -> ((Znth i values 0) < x))
.

Definition lower_bound_ll_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l < r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  ((( &( "m" ) )) # Int  |-> ((l + r ) ÷ 2 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (Int64Array.seg a 0 n values )
|--
  “ (0 <= ((l + r ) ÷ 2 )) ”
  &&  “ (((l + r ) ÷ 2 ) < n) ”
  &&  “ (x <= INT64_MAX) ”
  &&  “ (x >= INT64_MIN) ”
  &&  “ (r <= INT_MAX) ”
  &&  “ (l <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (r >= INT_MIN) ”
  &&  “ (l >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (l < r) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n) ”
  &&  “ (increasing values ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x)) ”
  &&  “ forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  ((( &( "m" ) )) # Int  |-> ((l + r ) ÷ 2 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "l" ) )) # Int  |-> l)
  **  ((( &( "r" ) )) # Int  |-> r)
  **  (Int64Array.seg a 0 n values )
) \/
(
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (x <= INT64_MAX)) (PreH2 : (x >= INT64_MIN)) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((l + r ) ÷ 2 ) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((l + r ) ÷ 2 ) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (0 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (0 <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH20 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  TT && emp 
|--
  “ (((l + r ) ÷ 2 ) < n) ”
  &&  “ (0 <= ((l + r ) ÷ 2 )) ”
  &&  emp
).

Definition lower_bound_ll_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (x <= INT64_MAX)) (PreH2 : (x >= INT64_MIN)) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((l + r ) ÷ 2 ) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((l + r ) ÷ 2 ) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (0 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (0 <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH20 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (((l + r ) ÷ 2 ) < n)
.

Definition lower_bound_ll_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (x <= INT64_MAX)) (PreH2 : (x >= INT64_MIN)) (PreH3 : (r <= INT_MAX)) (PreH4 : (l <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((l + r ) ÷ 2 ) <= INT_MAX)) (PreH7 : (r >= INT_MIN)) (PreH8 : (l >= INT_MIN)) (PreH9 : (n >= INT_MIN)) (PreH10 : (((l + r ) ÷ 2 ) >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (0 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (0 <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH20 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (0 <= ((l + r ) ÷ 2 ))
.

Definition lower_bound_ll_entail_wit_3_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) < x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (Int64Array.seg a 0 n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (((l + r ) ÷ 2 ) + 1 )) ”
  &&  “ ((((l + r ) ÷ 2 ) + 1 ) <= r) ”
  &&  “ (r <= n) ”
  &&  “ (increasing values ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < (((l + r ) ÷ 2 ) + 1 ))) -> ((Znth i values 0) < x)) ”
  &&  “ forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  (Int64Array.seg a 0 n values )
) \/
(
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) < x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  TT && emp 
|--
  “ forall (i : Z), (((0 <= i) /\ (i < (((l + r ) ÷ 2 ) + 1 ))) -> ((Znth i values 0) < x)) ”
  &&  “ ((((l + r ) ÷ 2 ) + 1 ) <= r) ”
  &&  emp
).

Definition lower_bound_ll_entail_wit_3_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) < x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  forall (i : Z), (((0 <= i) /\ (i < (((l + r ) ÷ 2 ) + 1 ))) -> ((Znth i values 0) < x))
.

Definition lower_bound_ll_entail_wit_3_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) < x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  ((((l + r ) ÷ 2 ) + 1 ) <= r)
.

Definition lower_bound_ll_entail_wit_3_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) >= x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (Int64Array.seg a 0 n values )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= ((l + r ) ÷ 2 )) ”
  &&  “ (((l + r ) ÷ 2 ) <= n) ”
  &&  “ (increasing values ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x)) ”
  &&  “ forall (i : Z), (((((l + r ) ÷ 2 ) <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  (Int64Array.seg a 0 n values )
) \/
(
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) >= x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  TT && emp 
|--
  “ forall (i : Z), (((((l + r ) ÷ 2 ) <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  “ (l <= ((l + r ) ÷ 2 )) ”
  &&  emp
).

Definition lower_bound_ll_entail_wit_3_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) >= x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  forall (i : Z), (((((l + r ) ÷ 2 ) <= i) /\ (i < n)) -> (x <= (Znth i values 0)))
.

Definition lower_bound_ll_entail_wit_3_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : ((Znth (((l + r ) ÷ 2 ) - 0 ) values 0) >= x)) (PreH2 : (0 <= ((l + r ) ÷ 2 ))) (PreH3 : (((l + r ) ÷ 2 ) < n)) (PreH4 : (x <= INT64_MAX)) (PreH5 : (x >= INT64_MIN)) (PreH6 : (r <= INT_MAX)) (PreH7 : (l <= INT_MAX)) (PreH8 : (n <= INT_MAX)) (PreH9 : (r >= INT_MIN)) (PreH10 : (l >= INT_MIN)) (PreH11 : (n >= INT_MIN)) (PreH12 : (l < r)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (0 <= n)) (PreH15 : (n <= 200000)) (PreH16 : (0 <= l)) (PreH17 : (l <= r)) (PreH18 : (r <= n)) (PreH19 : (increasing values )) (PreH20 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH21 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (l <= ((l + r ) ÷ 2 ))
.

Definition lower_bound_ll_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (Int64Array.seg a 0 n values )
|--
  “ (0 <= l) ”
  &&  “ (l <= n) ”
  &&  “ (LowerBoundResult values x l ) ”
  &&  (Int64Array.seg a 0 n values )
) \/
(
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  TT && emp 
|--
  “ (LowerBoundResult values x l ) ”
  &&  emp
).

Definition lower_bound_ll_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (l >= r)) (PreH2 : (n = ((@Zlength Z) (values)))) (PreH3 : (0 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= l)) (PreH6 : (l <= r)) (PreH7 : (r <= n)) (PreH8 : (increasing values )) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH10 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (LowerBoundResult values x l )
.

Definition lower_bound_ll_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (x: Z) (l: Z) (r: Z)  (PreH1 : (0 <= ((l + r ) ÷ 2 ))) (PreH2 : (((l + r ) ÷ 2 ) < n)) (PreH3 : (x <= INT64_MAX)) (PreH4 : (x >= INT64_MIN)) (PreH5 : (r <= INT_MAX)) (PreH6 : (l <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (r >= INT_MIN)) (PreH9 : (l >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (l < r)) (PreH12 : (n = ((@Zlength Z) (values)))) (PreH13 : (0 <= n)) (PreH14 : (n <= 200000)) (PreH15 : (0 <= l)) (PreH16 : (l <= r)) (PreH17 : (r <= n)) (PreH18 : (increasing values )) (PreH19 : forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x))) (PreH20 : forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0)))),
  (Int64Array.seg a 0 n values )
|--
  “ (0 <= ((l + r ) ÷ 2 )) ”
  &&  “ (((l + r ) ÷ 2 ) < n) ”
  &&  “ (x <= INT64_MAX) ”
  &&  “ (x >= INT64_MIN) ”
  &&  “ (r <= INT_MAX) ”
  &&  “ (l <= INT_MAX) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (r >= INT_MIN) ”
  &&  “ (l >= INT_MIN) ”
  &&  “ (n >= INT_MIN) ”
  &&  “ (l < r) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= l) ”
  &&  “ (l <= r) ”
  &&  “ (r <= n) ”
  &&  “ (increasing values ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < l)) -> ((Znth i values 0) < x)) ”
  &&  “ forall (i : Z), (((r <= i) /\ (i < n)) -> (x <= (Znth i values 0))) ”
  &&  (((a + (((l + r ) ÷ 2 ) * sizeof(INT64)))) # Int64  |-> (Znth (((l + r ) ÷ 2 ) - 0 ) values 0))
  **  (Int64Array.missing_i a ((l + r ) ÷ 2 ) 0 n values )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.undef_full retval_2 n )
  **  ((( &( "vals" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.undef_full retval n )
  **  ((( &( "a" ) )) # Ptr  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (Int64Array.full input n values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.seg vals 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg vals (i + 1 ) n )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.seg vals 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg vals (i + 1 ) n )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_4 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (sorted: (@list Z))  (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))),
(  ((( &( "un" ) )) # Int  |->_)
  **  (Int64Array.full vals n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
&&
(FnPtrSpec.cmp_ll.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (sorted: (@list Z))  (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))),
(  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "un" ) )) # Int  |-> 0)
  **  (Int64Array.full vals n sorted )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
&&
(FnPtrSpec.cmp_ll.default))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (((@Zlength Z) (storage)) = n)) (PreH12 : (Permutation values sorted )) (PreH13 : (increasing sorted )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage )),
  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((i - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i - 1 )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((un + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (un + 1 )) ”
.

Definition solver_safety_wit_10 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((un + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (un + 1 )) ”
.

Definition solver_safety_wit_12 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_13 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> (un + 1 ))
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_14 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> (un + 1 ))
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_15 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> (un + 1 ))
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_16 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> (un + 1 ))
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_17 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_18 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  (Int64Array.full retval_2 un ((@repeat_Z Z) (0) (un)) )
  **  ((( &( "right" ) )) # Ptr  |-> retval_2)
  **  (Int64Array.full retval un ((@repeat_Z Z) (0) (un)) )
  **  ((( &( "left" ) )) # Ptr  |-> retval)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full right un right_data )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth index right_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth index right_data 0) + 1 )) ”
.

Definition solver_safety_wit_21 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full right un right_data )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_22 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full right un ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full right un ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  ((( &( "ans" ) )) # Int64  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_25 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "ans" ) )) # Int64  |-> 0)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_26 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un right_data )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth ix right_data 0) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix right_data 0) - 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un right_data )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth i values 0) <> (INT64_MIN)) \/ (k <> (-1))) ”
  &&  “ (k <> 0) ”
.

Definition solver_safety_wit_29 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_30 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) = 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  ((( &( "lo" ) )) # Int64  |->_)
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth i values 0) <> (INT64_MIN)) \/ (k <> (-1))) ”
  &&  “ (k <> 0) ”
.

Definition solver_safety_wit_31 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) = 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |->_)
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth i values 0) * k ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i values 0) * k )) ”
.

Definition solver_safety_wit_32 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) )) ”
) \/
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) )) ”
).

Definition solver_safety_wit_32_split_goal_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_32_split_goal_2 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((INT64_MIN) <= (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) )) ”
.

Definition solver_safety_wit_33 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) )) ”
) \/
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) )) ”
).

Definition solver_safety_wit_33_split_goal_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_33_split_goal_2 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "ri" ) )) # Int  |-> retval_2)
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((INT64_MIN) <= ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) )) ”
.

Definition solver_safety_wit_34 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ))
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth ix left_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix left_data 0) + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ))
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth ix left_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix left_data 0) + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth ix left_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix left_data 0) + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth ix left_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix left_data 0) + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth ix left_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix left_data 0) + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_44 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth ix left_data 0) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth ix left_data 0) + 1 )) ”
.

Definition solver_safety_wit_45 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_46 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ))
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_47 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ))
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_48 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_49 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_50 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_51 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_52 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_53 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_54 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_55 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_56 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_57 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (Int64Array.undef_full retval_2 n )
  **  (Int64Array.undef_full retval n )
  **  (Int64Array.full input n values )
|--
  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.seg retval 0 0 ((@sublist Z) (0) (0) (values)) )
  **  (Int64Array.undef_seg retval 0 n )
  **  (Int64Array.seg retval_2 0 0 ((@sublist Z) (0) (0) (values)) )
  **  (Int64Array.undef_seg retval_2 0 n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ (((@sublist Z) (0) (0) (values)) = (@nil Z)) ”
  &&  “ (((@sublist Z) (0) (0) (values)) = (@nil Z)) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (((@sublist Z) (0) (0) (values)) = (@nil Z))
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (1 <= k)) (PreH4 : (k <= 200000)) (PreH5 : (1 <= ((@Zlength Z) (values)))) (PreH6 : (((@Zlength Z) (values)) <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH8 : (n = ((@Zlength Z) (values)))),
  (((@sublist Z) (0) (0) (values)) = (@nil Z))
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.seg vals 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg vals (i + 1 ) n )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (values)) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  (Int64Array.seg vals 0 (i + 1 ) ((@sublist Z) (0) ((i + 1 )) (values)) )
  **  (Int64Array.undef_seg vals (i + 1 ) n )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  TT && emp 
|--
  “ (((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (values))) ”
  &&  “ (((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (values))) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (values)))
.

Definition solver_entail_wit_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) = ((@sublist Z) (0) ((i + 1 )) (values)))
.

Definition solver_entail_wit_3 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg a i n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n values )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  TT && emp 
|--
  “ (((@sublist Z) (0) (i) (values)) = values) ”
  &&  “ (((@sublist Z) (0) (i) (values)) = values) ”
  &&  emp
).

Definition solver_entail_wit_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (((@sublist Z) (0) (i) (values)) = values)
.

Definition solver_entail_wit_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (((@sublist Z) (0) (i) (values)) = values)
.

Definition solver_entail_wit_4 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (sorted: (@list Z))  (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))),
(  (Int64Array.full vals n sorted )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
&&
(FnPtrSpec.cmp_ll.default))
|--
  EX (sorted_2: (@list Z))  (storage: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (CompressionState sorted_2 0 0 storage ) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (sorted: (@list Z))  (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))),
(  TT && emp 
&&
(FnPtrSpec.cmp_ll.default))
|--
  “ (CompressionState sorted 0 0 sorted ) ”
  &&  emp
).

Definition solver_entail_wit_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (a: Z) (vals: Z) (sorted: (@list Z))  (PreH1 : (Permutation values sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))),
  (CompressionState sorted 0 0 sorted )
.

Definition solver_entail_wit_5_1 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  EX (sorted_2: (@list Z))  (storage_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (storage_2)) = n) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (un + 1 )) ”
  &&  “ ((un + 1 ) <= (i + 1 )) ”
  &&  “ (CompressionState sorted_2 (i + 1 ) (un + 1 ) storage_2 ) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  TT && emp 
|--
  “ (CompressionState values (0 + 1 ) (un + 1 ) ((@replace_Znth Z) (un) ((Znth 0 storage 0)) (storage)) ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (un) ((Znth 0 storage 0)) (storage)))) = n) ”
  &&  emp
).

Definition solver_entail_wit_5_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (CompressionState values (0 + 1 ) (un + 1 ) ((@replace_Znth Z) (un) ((Znth 0 storage 0)) (storage)) )
.

Definition solver_entail_wit_5_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (increasing values )
.

Definition solver_entail_wit_5_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Permutation values values )
.

Definition solver_entail_wit_5_1_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (((@Zlength Z) (((@replace_Znth Z) (un) ((Znth 0 storage 0)) (storage)))) = n)
.

Definition solver_entail_wit_5_2 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  EX (sorted_2: (@list Z))  (storage_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (storage_2)) = n) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (un + 1 )) ”
  &&  “ ((un + 1 ) <= (i + 1 )) ”
  &&  “ (CompressionState sorted_2 (i + 1 ) (un + 1 ) storage_2 ) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  TT && emp 
|--
  “ (CompressionState values (i + 1 ) (un + 1 ) ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)))) = n) ”
  &&  emp
).

Definition solver_entail_wit_5_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (CompressionState values (i + 1 ) (un + 1 ) ((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)) )
.

Definition solver_entail_wit_5_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (increasing values )
.

Definition solver_entail_wit_5_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Permutation values values )
.

Definition solver_entail_wit_5_2_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (((@Zlength Z) (((@replace_Znth Z) (un) ((Znth i storage 0)) (storage)))) = n)
.

Definition solver_entail_wit_5_3 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  EX (sorted_2: (@list Z))  (storage_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (storage_2)) = n) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= (i + 1 )) ”
  &&  “ (CompressionState sorted_2 (i + 1 ) un storage_2 ) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  TT && emp 
|--
  “ (CompressionState values (i + 1 ) un storage ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  emp
).

Definition solver_entail_wit_5_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (CompressionState values (i + 1 ) un storage )
.

Definition solver_entail_wit_5_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (increasing values )
.

Definition solver_entail_wit_5_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) = (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Permutation values values )
.

Definition solver_entail_wit_6 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (((@Zlength Z) (storage)) = n)) (PreH12 : (Permutation values sorted )) (PreH13 : (increasing sorted )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage )),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage )
|--
  EX (sorted_2: (@list Z))  (keys: (@list Z))  (tail: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (((@Zlength Z) (storage)) = n)) (PreH12 : (Permutation values sorted )) (PreH13 : (increasing sorted )) (PreH14 : (0 <= i)) (PreH15 : (i <= n)) (PreH16 : (0 <= un)) (PreH17 : (un <= i)) (PreH18 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
|--
  EX (sorted_2: (@list Z))  (keys: (@list Z))  (tail: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
).

Definition solver_entail_wit_7 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (Int64Array.full retval_2 un ((@repeat_Z Z) (0) (un)) )
  **  (Int64Array.full retval un ((@repeat_Z Z) (0) (un)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data: (@list Z))  (right_data: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (retval <> 0) ”
  &&  “ (retval_2 <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (RightBuildState values 0 keys_2 right_data ) ”
  &&  “ (left_data = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= 0))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full retval un left_data )
  **  (Int64Array.full retval_2 un right_data )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@repeat_Z Z) (0) (((@Zlength Z) (keys)))) 0)) /\ ((Znth j ((@repeat_Z Z) (0) (((@Zlength Z) (keys)))) 0) <= 0))) ”
  &&  “ (RightBuildState values 0 keys ((@repeat_Z Z) (0) (un)) ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (un)))) = un) ”
  &&  “ (((@Zlength Z) (((@repeat_Z Z) (0) (un)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_7_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@repeat_Z Z) (0) (((@Zlength Z) (keys)))) 0)) /\ ((Znth j ((@repeat_Z Z) (0) (((@Zlength Z) (keys)))) 0) <= 0)))
.

Definition solver_entail_wit_7_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (RightBuildState values 0 keys ((@repeat_Z Z) (0) (un)) )
.

Definition solver_entail_wit_7_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_7_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (increasing values )
.

Definition solver_entail_wit_7_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (Permutation values values )
.

Definition solver_entail_wit_7_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (((@Zlength Z) (((@repeat_Z Z) (0) (un)))) = un)
.

Definition solver_entail_wit_7_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 <> 0)) (PreH2 : (retval <> 0)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (keys)) = un)) (PreH14 : (((@Zlength Z) (tail)) = (n - un ))) (PreH15 : (Permutation values sorted )) (PreH16 : (increasing sorted )) (PreH17 : (UniqueKeys sorted keys )) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (((@Zlength Z) (((@repeat_Z Z) (0) (un)))) = un)
.

Definition solver_entail_wit_8 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < un) ”
  &&  “ (KeyAt keys_2 (Znth i values 0) retval ) ”
  &&  “ (RightBuildState values i keys_2 right_data_2 ) ”
  &&  “ (left_data_2 = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= i))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  TT && emp 
|--
  “ (KeyAt keys (Znth i values 0) retval ) ”
  &&  “ (retval < un) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  emp
).

Definition solver_entail_wit_8_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (KeyAt keys (Znth i values 0) retval )
.

Definition solver_entail_wit_8_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (retval < un)
.

Definition solver_entail_wit_8_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_8_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (increasing values )
.

Definition solver_entail_wit_8_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Permutation values values )
.

Definition solver_entail_wit_8_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (RightBuildState values i keys right_data )) (PreH29 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (((@Zlength Z) (left_data)) = un)
.

Definition solver_entail_wit_9 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full right un ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (RightBuildState values (i + 1 ) keys_2 right_data_2 ) ”
  &&  “ (left_data_2 = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (i + 1 )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) 0) <= (i + 1 )))) ”
  &&  “ (RightBuildState values (i + 1 ) keys ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  emp
).

Definition solver_entail_wit_9_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_9_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (RightBuildState values (i + 1 ) keys ((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)) )
.

Definition solver_entail_wit_9_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_9_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (increasing values )
.

Definition solver_entail_wit_9_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Permutation values values )
.

Definition solver_entail_wit_9_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (((@Zlength Z) (((@replace_Znth Z) (index) (((Znth index right_data 0) + 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_9_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (((@Zlength Z) (left_data)) = un)
.

Definition solver_entail_wit_10 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((n * n ) * n )) ”
  &&  “ (CountingState k values 0 keys_2 left_data_2 right_data_2 0 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= 0))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - 0 )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (((@Zlength Z) (values)) - 0 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@repeat_Z Z) (0) (un)) 0)) /\ ((Znth j ((@repeat_Z Z) (0) (un)) 0) <= 0))) ”
  &&  “ (CountingState k values 0 keys left_data right_data 0 ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  emp
).

Definition solver_entail_wit_10_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (((@Zlength Z) (values)) - 0 ))))
.

Definition solver_entail_wit_10_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@repeat_Z Z) (0) (un)) 0)) /\ ((Znth j ((@repeat_Z Z) (0) (un)) 0) <= 0)))
.

Definition solver_entail_wit_10_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (CountingState k values 0 keys left_data right_data 0 )
.

Definition solver_entail_wit_10_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_10_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (increasing values )
.

Definition solver_entail_wit_10_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Permutation values values )
.

Definition solver_entail_wit_11 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < un) ”
  &&  “ (KeyAt keys_2 (Znth i values 0) retval ) ”
  &&  “ (CountingState k values i keys_2 left_data_2 right_data_2 ans ) ”
  &&  “ (1 <= (Znth retval right_data_2 0)) ”
  &&  “ ((Znth retval right_data_2 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - i )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ ((Znth retval right_data 0) <= (n - i )) ”
  &&  “ (1 <= (Znth retval right_data 0)) ”
  &&  “ (KeyAt keys (Znth i values 0) retval ) ”
  &&  “ (retval < un) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  emp
).

Definition solver_entail_wit_11_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((Znth retval right_data 0) <= (n - i ))
.

Definition solver_entail_wit_11_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (1 <= (Znth retval right_data 0))
.

Definition solver_entail_wit_11_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (KeyAt keys (Znth i values 0) retval )
.

Definition solver_entail_wit_11_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (retval < un)
.

Definition solver_entail_wit_11_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_11_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_11_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys (Znth i values 0) retval )) (PreH4 : (i < n)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= i)) (PreH27 : (i <= n)) (PreH28 : (0 <= ans)) (PreH29 : (ans <= ((n * n ) * n ))) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_1 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) )) ”
  &&  “ ((ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) <= ((n * n ) * n )) ”
  &&  “ (CountingState k values (i + 1 ) keys_2 left_data_2 right_data_2 (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= (i + 1 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - (i + 1 ) )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 )))) ”
  &&  “ (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) ) ”
  &&  “ ((ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) <= ((n * n ) * n )) ”
  &&  “ (0 <= (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) )) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_12_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) ))))
.

Definition solver_entail_wit_12_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_12_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) )
.

Definition solver_entail_wit_12_1_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ) <= ((n * n ) * n ))
.

Definition solver_entail_wit_12_1_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (0 <= (ans + ((Znth retval left_data 0) * (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) ) ))
.

Definition solver_entail_wit_12_1_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_12_1_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_12_1_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_1_split_goal_9 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_12_1_split_goal_10 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un)
.

Definition solver_entail_wit_12_2 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values (i + 1 ) keys_2 left_data_2 right_data_2 ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= (i + 1 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - (i + 1 ) )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 )))) ”
  &&  “ (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_12_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) ))))
.

Definition solver_entail_wit_12_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_12_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans )
.

Definition solver_entail_wit_12_2_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_12_2_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_12_2_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_2_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_12_2_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un)
.

Definition solver_entail_wit_12_3 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values (i + 1 ) keys_2 left_data_2 right_data_2 ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= (i + 1 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - (i + 1 ) )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 )))) ”
  &&  “ (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_12_3_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) ))))
.

Definition solver_entail_wit_12_3_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_12_3_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans )
.

Definition solver_entail_wit_12_3_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_12_3_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_12_3_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_3_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_12_3_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un)
.

Definition solver_entail_wit_12_4 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values (i + 1 ) keys_2 left_data_2 right_data_2 ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= (i + 1 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - (i + 1 ) )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 )))) ”
  &&  “ (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_12_4_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) ))))
.

Definition solver_entail_wit_12_4_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_12_4_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans )
.

Definition solver_entail_wit_12_4_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_12_4_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_12_4_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_4_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_12_4_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un)
.

Definition solver_entail_wit_12_5 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values (i + 1 ) keys_2 left_data_2 right_data_2 ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= (i + 1 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - (i + 1 ) )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 )))) ”
  &&  “ (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_12_5_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) ))))
.

Definition solver_entail_wit_12_5_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_12_5_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans )
.

Definition solver_entail_wit_12_5_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_12_5_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_12_5_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_5_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_12_5_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un)
.

Definition solver_entail_wit_12_6 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  EX (sorted_2: (@list Z))  (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (UniqueKeys sorted_2 keys_2 ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys_2 0)) /\ ((Znth j keys_2 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values (i + 1 ) keys_2 left_data_2 right_data_2 ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data_2 0)) /\ ((Znth j left_data_2 0) <= (i + 1 )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data_2 0)) /\ ((Znth j right_data_2 0) <= (n - (i + 1 ) )))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys_2 )
  **  (Int64Array.seg vals un n tail_2 )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  TT && emp 
|--
  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) )))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 )))) ”
  &&  “ (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans ) ”
  &&  “ (UniqueKeys values keys ) ”
  &&  “ (increasing values ) ”
  &&  “ (Permutation values values ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un) ”
  &&  emp
).

Definition solver_entail_wit_12_6_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0) <= (((@Zlength Z) (values)) - (i + 1 ) ))))
.

Definition solver_entail_wit_12_6_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  forall (j : Z), (((0 <= j) /\ (j < ((@Zlength Z) (keys)))) -> ((0 <= (Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0)) /\ ((Znth j ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) 0) <= (i + 1 ))))
.

Definition solver_entail_wit_12_6_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (CountingState k values (i + 1 ) keys ((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)) ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) ans )
.

Definition solver_entail_wit_12_6_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (UniqueKeys values keys )
.

Definition solver_entail_wit_12_6_split_goal_5 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (increasing values )
.

Definition solver_entail_wit_12_6_split_goal_6 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Permutation values values )
.

Definition solver_entail_wit_12_6_split_goal_7 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)))) = un)
.

Definition solver_entail_wit_12_6_split_goal_8 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (((@Zlength Z) (((@replace_Znth Z) (ix) (((Znth ix left_data 0) + 1 )) (left_data)))) = un)
.

Definition solver_entail_wit_13 :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (CountingState k values i keys left_data right_data ans )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  EX (keys_2: (@list Z))  (tail_2: (@list Z))  (left_data_2: (@list Z))  (right_data_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (Spec k values ans ) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data_2)) = un) ”
  &&  “ (((@Zlength Z) (right_data_2)) = un) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n ((@app Z) (keys_2) (tail_2)) )
  **  (Int64Array.full left un left_data_2 )
  **  (Int64Array.full right un right_data_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (i >= n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (CountingState k values i keys left_data right_data ans )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  EX (keys_2: (@list Z))  (tail_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (Spec k values ans ) ”
  &&  “ (((@Zlength Z) (keys_2)) = un) ”
  &&  “ (((@Zlength Z) (tail_2)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  (Int64Array.full vals n ((@app Z) (keys_2) (tail_2)) )
).

Definition solver_return_wit_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (ans: Z) (un: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (Spec k values ans )) (PreH3 : (((@Zlength Z) (keys)) = un)) (PreH4 : (((@Zlength Z) (tail)) = (n - un ))) (PreH5 : (((@Zlength Z) (left_data)) = un)) (PreH6 : (((@Zlength Z) (right_data)) = un)),
  (Int64Array.full input n values )
|--
  “ (Spec k values ans ) ”
  &&  (Int64Array.full input n values )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 200000)) (PreH3 : (1 <= ((@Zlength Z) (values)))) (PreH4 : (((@Zlength Z) (values)) <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH6 : (n = ((@Zlength Z) (values)))),
  (Int64Array.full input n values )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT64) ) = (n * sizeof(INT64) )) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.full input n values )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (1 <= k)) (PreH3 : (k <= 200000)) (PreH4 : (1 <= ((@Zlength Z) (values)))) (PreH5 : (((@Zlength Z) (values)) <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (Int64Array.undef_full retval n )
  **  (Int64Array.full input n values )
|--
  “ (0 <= n) ”
  &&  “ ((n * sizeof(INT64) ) = (n * sizeof(INT64) )) ”
  &&  “ (retval <> 0) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (values)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (values)))) -> (((-1000000000) <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (Int64Array.undef_full retval n )
  **  (Int64Array.full input n values )
.

Definition solver_partial_solve_wit_3 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg a i n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((input + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i input i 0 n values )
  **  (Int64Array.seg a 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg a i n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
.

Definition solver_partial_solve_wit_4 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg a i n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
.

Definition solver_partial_solve_wit_5 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((input + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i input i 0 n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
.

Definition solver_partial_solve_wit_6 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)),
  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
  **  (Int64Array.undef_seg vals i n )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.undef_seg vals (i + 1 ) n )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg a 0 (i + 1 ) ((@app Z) (((@sublist Z) (0) (i) (values))) (((@cons Z) ((Znth i values 0)) ((@nil Z))))) )
  **  (Int64Array.undef_seg a (i + 1 ) n )
  **  (Int64Array.seg vals 0 i ((@sublist Z) (0) (i) (values)) )
.

Definition solver_partial_solve_wit_7 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (a: Z) (vals: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= 200000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))),
(  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n values )
&&
(FnPtrSpec.cmp_ll.default))
|--
(  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  (Int64Array.full vals n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
&&
(FnPtrSpec.cmp_ll.default))
.

Definition solver_partial_solve_wit_8 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage )
|--
  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= i) ”
  &&  “ (CompressionState sorted i un storage ) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64  |-> (Znth i storage 0))
  **  (Int64Array.missing_i vals i 0 n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_9 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i <> 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= i) ”
  &&  “ (CompressionState sorted i un storage ) ”
  &&  (((vals + ((i - 1 ) * sizeof(INT64)))) # Int64  |-> (Znth (i - 1 ) storage 0))
  **  (Int64Array.missing_i vals (i - 1 ) 0 n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_10 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n storage )
|--
  “ (i = 0) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= i) ”
  &&  “ (CompressionState sorted i un storage ) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64  |-> (Znth i storage 0))
  **  (Int64Array.missing_i vals i 0 n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_11 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : (i = 0)) (PreH2 : (i < n)) (PreH3 : (a <> 0)) (PreH4 : (vals <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (storage)) = n)) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (0 <= i)) (PreH16 : (i <= n)) (PreH17 : (0 <= un)) (PreH18 : (un <= i)) (PreH19 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ (i = 0) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= i) ”
  &&  “ (CompressionState sorted i un storage ) ”
  &&  (((vals + (un * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i vals un 0 n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_12 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((Znth i storage 0) <> (Znth (i - 1 ) storage 0)) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= i) ”
  &&  “ (CompressionState sorted i un storage ) ”
  &&  (((vals + (i * sizeof(INT64)))) # Int64  |-> (Znth i storage 0))
  **  (Int64Array.missing_i vals i 0 n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_13 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (storage: (@list Z)) (a: Z) (vals: Z) (i: Z) (un: Z)  (PreH1 : ((Znth i storage 0) <> (Znth (i - 1 ) storage 0))) (PreH2 : (i <> 0)) (PreH3 : (i < n)) (PreH4 : (a <> 0)) (PreH5 : (vals <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH12 : (((@Zlength Z) (sorted)) = n)) (PreH13 : (((@Zlength Z) (storage)) = n)) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (0 <= un)) (PreH19 : (un <= i)) (PreH20 : (CompressionState sorted i un storage )),
  (Int64Array.full vals n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
|--
  “ ((Znth i storage 0) <> (Znth (i - 1 ) storage 0)) ”
  &&  “ (i <> 0) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (storage)) = n) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= i) ”
  &&  “ (CompressionState sorted i un storage ) ”
  &&  (((vals + (un * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i vals un 0 n storage )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
.

Definition solver_partial_solve_wit_14 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (n = ((@Zlength Z) (values)))) (PreH4 : (1 <= k)) (PreH5 : (k <= 200000)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (1 <= un)) (PreH9 : (un <= n)) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : (((@Zlength Z) (keys)) = un)) (PreH12 : (((@Zlength Z) (tail)) = (n - un ))) (PreH13 : (Permutation values sorted )) (PreH14 : (increasing sorted )) (PreH15 : (UniqueKeys sorted keys )) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (0 <= un) ”
  &&  “ (un = un) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_15 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (a: Z) (vals: Z) (un: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (n = ((@Zlength Z) (values)))) (PreH5 : (1 <= k)) (PreH6 : (k <= 200000)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (1 <= un)) (PreH10 : (un <= n)) (PreH11 : (((@Zlength Z) (sorted)) = n)) (PreH12 : (((@Zlength Z) (keys)) = un)) (PreH13 : (((@Zlength Z) (tail)) = (n - un ))) (PreH14 : (Permutation values sorted )) (PreH15 : (increasing sorted )) (PreH16 : (UniqueKeys sorted keys )) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH18 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))),
  (Int64Array.full retval un ((@repeat_Z Z) (0) (un)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (0 <= un) ”
  &&  “ (un = un) ”
  &&  “ (sizeof(INT64) = sizeof(INT64)) ”
  &&  “ (retval <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  (Int64Array.full retval un ((@repeat_Z Z) (0) (un)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_16 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (RightBuildState values i keys right_data ) ”
  &&  “ (left_data = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_17_pure :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full a n values )
  **  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (increasing keys ) ”
) \/
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (i <= INT_MAX)) (PreH4 : (un <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (un >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (((@Zlength Z) (sorted)) = n)) (PreH22 : (((@Zlength Z) (keys)) = un)) (PreH23 : (((@Zlength Z) (tail)) = (n - un ))) (PreH24 : (((@Zlength Z) (left_data)) = un)) (PreH25 : (((@Zlength Z) (right_data)) = un)) (PreH26 : (Permutation values sorted )) (PreH27 : (increasing sorted )) (PreH28 : (UniqueKeys sorted keys )) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (RightBuildState values i keys right_data )) (PreH34 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full a n values )
  **  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (increasing keys ) ”
).

Definition solver_partial_solve_wit_17_pure_split_goal_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (k <= INT64_MAX)) (PreH2 : (k >= INT64_MIN)) (PreH3 : (i <= INT_MAX)) (PreH4 : (un <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (i >= INT_MIN)) (PreH7 : (un >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (i < n)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (((@Zlength Z) (sorted)) = n)) (PreH22 : (((@Zlength Z) (keys)) = un)) (PreH23 : (((@Zlength Z) (tail)) = (n - un ))) (PreH24 : (((@Zlength Z) (left_data)) = un)) (PreH25 : (((@Zlength Z) (right_data)) = un)) (PreH26 : (Permutation values sorted )) (PreH27 : (increasing sorted )) (PreH28 : (UniqueKeys sorted keys )) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH30 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH31 : (0 <= i)) (PreH32 : (i <= n)) (PreH33 : (RightBuildState values i keys right_data )) (PreH34 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full a n values )
  **  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (increasing keys ) ”
.

Definition solver_partial_solve_wit_17_aux :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (RightBuildState values i keys right_data )) (PreH26 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH27 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (un = ((@Zlength Z) (keys))) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= 200000) ”
  &&  “ (increasing keys ) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (RightBuildState values i keys right_data ) ”
  &&  “ (left_data = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i))) ”
  &&  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_17 := solver_partial_solve_wit_17_pure -> solver_partial_solve_wit_17_aux.

Definition solver_partial_solve_wit_18 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= index) ”
  &&  “ (index < un) ”
  &&  “ (KeyAt keys (Znth i values 0) index ) ”
  &&  “ (RightBuildState values i keys right_data ) ”
  &&  “ (left_data = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i))) ”
  &&  (((right + (index * sizeof(INT64)))) # Int64  |-> (Znth index right_data 0))
  **  (Int64Array.missing_i right index 0 un right_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_19 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (index: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (((@Zlength Z) (sorted)) = n)) (PreH15 : (((@Zlength Z) (keys)) = un)) (PreH16 : (((@Zlength Z) (tail)) = (n - un ))) (PreH17 : (((@Zlength Z) (left_data)) = un)) (PreH18 : (((@Zlength Z) (right_data)) = un)) (PreH19 : (Permutation values sorted )) (PreH20 : (increasing sorted )) (PreH21 : (UniqueKeys sorted keys )) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH23 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH24 : (0 <= index)) (PreH25 : (index < un)) (PreH26 : (KeyAt keys (Znth i values 0) index )) (PreH27 : (RightBuildState values i keys right_data )) (PreH28 : (left_data = ((@repeat_Z Z) (0) (un)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i)))),
  (Int64Array.full right un right_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= index) ”
  &&  “ (index < un) ”
  &&  “ (KeyAt keys (Znth i values 0) index ) ”
  &&  “ (RightBuildState values i keys right_data ) ”
  &&  “ (left_data = ((@repeat_Z Z) (0) (un))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= i))) ”
  &&  (((right + (index * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i right index 0 un right_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_20 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (CountingState k values i keys left_data right_data ans )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_21_pure :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (CountingState k values i keys left_data right_data ans )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  ((( &( "ix" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (increasing keys ) ”
) \/
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (ans <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (ans >= INT64_MIN)) (PreH4 : (k >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (un <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (un >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (((@Zlength Z) (sorted)) = n)) (PreH24 : (((@Zlength Z) (keys)) = un)) (PreH25 : (((@Zlength Z) (tail)) = (n - un ))) (PreH26 : (((@Zlength Z) (left_data)) = un)) (PreH27 : (((@Zlength Z) (right_data)) = un)) (PreH28 : (Permutation values sorted )) (PreH29 : (increasing sorted )) (PreH30 : (UniqueKeys sorted keys )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH33 : (0 <= i)) (PreH34 : (i <= n)) (PreH35 : (0 <= ans)) (PreH36 : (ans <= ((n * n ) * n ))) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH39 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  ((( &( "ix" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (increasing keys ) ”
).

Definition solver_partial_solve_wit_21_pure_split_goal_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (ans <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (ans >= INT64_MIN)) (PreH4 : (k >= INT64_MIN)) (PreH5 : (i <= INT_MAX)) (PreH6 : (un <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : (i >= INT_MIN)) (PreH9 : (un >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (i < n)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (((@Zlength Z) (sorted)) = n)) (PreH24 : (((@Zlength Z) (keys)) = un)) (PreH25 : (((@Zlength Z) (tail)) = (n - un ))) (PreH26 : (((@Zlength Z) (left_data)) = un)) (PreH27 : (((@Zlength Z) (right_data)) = un)) (PreH28 : (Permutation values sorted )) (PreH29 : (increasing sorted )) (PreH30 : (UniqueKeys sorted keys )) (PreH31 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH33 : (0 <= i)) (PreH34 : (i <= n)) (PreH35 : (0 <= ans)) (PreH36 : (ans <= ((n * n ) * n ))) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH39 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  ((( &( "ix" ) )) # Int  |->_)
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (increasing keys ) ”
.

Definition solver_partial_solve_wit_21_aux :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z)  (PreH1 : (i < n)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (((@Zlength Z) (sorted)) = n)) (PreH14 : (((@Zlength Z) (keys)) = un)) (PreH15 : (((@Zlength Z) (tail)) = (n - un ))) (PreH16 : (((@Zlength Z) (left_data)) = un)) (PreH17 : (((@Zlength Z) (right_data)) = un)) (PreH18 : (Permutation values sorted )) (PreH19 : (increasing sorted )) (PreH20 : (UniqueKeys sorted keys )) (PreH21 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH22 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH23 : (0 <= i)) (PreH24 : (i <= n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (CountingState k values i keys left_data right_data ans )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (un = ((@Zlength Z) (keys))) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= 200000) ”
  &&  “ (increasing keys ) ”
  &&  “ (i < n) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_21 := solver_partial_solve_wit_21_pure -> solver_partial_solve_wit_21_aux.

Definition solver_partial_solve_wit_22 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((right + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix right_data 0))
  **  (Int64Array.missing_i right ix 0 un right_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_23 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un right_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((right + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i right ix 0 un right_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_24 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (a <> 0)) (PreH2 : (vals <> 0)) (PreH3 : (left <> 0)) (PreH4 : (right <> 0)) (PreH5 : (n = ((@Zlength Z) (values)))) (PreH6 : (1 <= k)) (PreH7 : (k <= 200000)) (PreH8 : (1 <= n)) (PreH9 : (n <= 200000)) (PreH10 : (1 <= un)) (PreH11 : (un <= n)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= ans)) (PreH15 : (ans <= ((n * n ) * n ))) (PreH16 : (((@Zlength Z) (sorted)) = n)) (PreH17 : (((@Zlength Z) (keys)) = un)) (PreH18 : (((@Zlength Z) (tail)) = (n - un ))) (PreH19 : (((@Zlength Z) (left_data)) = un)) (PreH20 : (((@Zlength Z) (right_data)) = un)) (PreH21 : (Permutation values sorted )) (PreH22 : (increasing sorted )) (PreH23 : (UniqueKeys sorted keys )) (PreH24 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH26 : (0 <= ix)) (PreH27 : (ix < un)) (PreH28 : (KeyAt keys (Znth i values 0) ix )) (PreH29 : (CountingState k values i keys left_data right_data ans )) (PreH30 : (1 <= (Znth ix right_data 0))) (PreH31 : ((Znth ix right_data 0) <= (n - i ))) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_25 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) = 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_26 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) = 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((a + (i * sizeof(INT64)))) # Int64  |-> (Znth i values 0))
  **  (Int64Array.missing_i a i 0 n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_27_pure :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) = 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((( &( "li" ) )) # Int  |->_)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (increasing keys ) ”
) \/
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (ans <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (((Znth i values 0) ÷ k ) <= INT64_MAX)) (PreH4 : (((Znth i values 0) * k ) <= INT64_MAX)) (PreH5 : (ans >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (((Znth i values 0) ÷ k ) >= INT64_MIN)) (PreH8 : (((Znth i values 0) * k ) >= INT64_MIN)) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (ix >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (un >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (((Znth i values 0) % ( k ) ) = 0)) (PreH18 : (a <> 0)) (PreH19 : (vals <> 0)) (PreH20 : (left <> 0)) (PreH21 : (right <> 0)) (PreH22 : (n = ((@Zlength Z) (values)))) (PreH23 : (1 <= k)) (PreH24 : (k <= 200000)) (PreH25 : (1 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (1 <= un)) (PreH28 : (un <= n)) (PreH29 : (0 <= i)) (PreH30 : (i < n)) (PreH31 : (0 <= ans)) (PreH32 : (ans <= ((n * n ) * n ))) (PreH33 : (((@Zlength Z) (sorted)) = n)) (PreH34 : (((@Zlength Z) (keys)) = un)) (PreH35 : (((@Zlength Z) (tail)) = (n - un ))) (PreH36 : (((@Zlength Z) (left_data)) = un)) (PreH37 : (((@Zlength Z) (right_data)) = un)) (PreH38 : (Permutation values sorted )) (PreH39 : (increasing sorted )) (PreH40 : (UniqueKeys sorted keys )) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH43 : (0 <= ix)) (PreH44 : (ix < un)) (PreH45 : (KeyAt keys (Znth i values 0) ix )) (PreH46 : (CountingState k values i keys left_data right_data ans )) (PreH47 : (1 <= (Znth ix right_data 0))) (PreH48 : ((Znth ix right_data 0) <= (n - i ))) (PreH49 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH50 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((( &( "li" ) )) # Int  |->_)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (increasing keys ) ”
).

Definition solver_partial_solve_wit_27_pure_split_goal_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (ans <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (((Znth i values 0) ÷ k ) <= INT64_MAX)) (PreH4 : (((Znth i values 0) * k ) <= INT64_MAX)) (PreH5 : (ans >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (((Znth i values 0) ÷ k ) >= INT64_MIN)) (PreH8 : (((Znth i values 0) * k ) >= INT64_MIN)) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (ix >= INT_MIN)) (PreH14 : (i >= INT_MIN)) (PreH15 : (un >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : (((Znth i values 0) % ( k ) ) = 0)) (PreH18 : (a <> 0)) (PreH19 : (vals <> 0)) (PreH20 : (left <> 0)) (PreH21 : (right <> 0)) (PreH22 : (n = ((@Zlength Z) (values)))) (PreH23 : (1 <= k)) (PreH24 : (k <= 200000)) (PreH25 : (1 <= n)) (PreH26 : (n <= 200000)) (PreH27 : (1 <= un)) (PreH28 : (un <= n)) (PreH29 : (0 <= i)) (PreH30 : (i < n)) (PreH31 : (0 <= ans)) (PreH32 : (ans <= ((n * n ) * n ))) (PreH33 : (((@Zlength Z) (sorted)) = n)) (PreH34 : (((@Zlength Z) (keys)) = un)) (PreH35 : (((@Zlength Z) (tail)) = (n - un ))) (PreH36 : (((@Zlength Z) (left_data)) = un)) (PreH37 : (((@Zlength Z) (right_data)) = un)) (PreH38 : (Permutation values sorted )) (PreH39 : (increasing sorted )) (PreH40 : (UniqueKeys sorted keys )) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH43 : (0 <= ix)) (PreH44 : (ix < un)) (PreH45 : (KeyAt keys (Znth i values 0) ix )) (PreH46 : (CountingState k values i keys left_data right_data ans )) (PreH47 : (1 <= (Znth ix right_data 0))) (PreH48 : ((Znth ix right_data 0) <= (n - i ))) (PreH49 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH50 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((( &( "li" ) )) # Int  |->_)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (increasing keys ) ”
.

Definition solver_partial_solve_wit_27_aux :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) = 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (un = ((@Zlength Z) (keys))) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= 200000) ”
  &&  “ (increasing keys ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_27 := solver_partial_solve_wit_27_pure -> solver_partial_solve_wit_27_aux.

Definition solver_partial_solve_wit_28_pure :=
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH4 : (((Znth i values 0) % ( k ) ) = 0)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= ((n * n ) * n ))) (PreH20 : (((@Zlength Z) (sorted)) = n)) (PreH21 : (((@Zlength Z) (keys)) = un)) (PreH22 : (((@Zlength Z) (tail)) = (n - un ))) (PreH23 : (((@Zlength Z) (left_data)) = un)) (PreH24 : (((@Zlength Z) (right_data)) = un)) (PreH25 : (Permutation values sorted )) (PreH26 : (increasing sorted )) (PreH27 : (UniqueKeys sorted keys )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH30 : (0 <= ix)) (PreH31 : (ix < un)) (PreH32 : (KeyAt keys (Znth i values 0) ix )) (PreH33 : (CountingState k values i keys left_data right_data ans )) (PreH34 : (1 <= (Znth ix right_data 0))) (PreH35 : ((Znth ix right_data 0) <= (n - i ))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH37 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((( &( "ri" ) )) # Int  |->_)
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (increasing keys ) ”
) \/
(
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z)  (PreH1 : (ans <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (((Znth i values 0) ÷ k ) <= INT64_MAX)) (PreH4 : (((Znth i values 0) * k ) <= INT64_MAX)) (PreH5 : (ans >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (((Znth i values 0) ÷ k ) >= INT64_MIN)) (PreH8 : (((Znth i values 0) * k ) >= INT64_MIN)) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (retval <= INT_MAX)) (PreH14 : (ix >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (un >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (0 <= retval)) (PreH20 : (retval <= un)) (PreH21 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH22 : (((Znth i values 0) % ( k ) ) = 0)) (PreH23 : (a <> 0)) (PreH24 : (vals <> 0)) (PreH25 : (left <> 0)) (PreH26 : (right <> 0)) (PreH27 : (n = ((@Zlength Z) (values)))) (PreH28 : (1 <= k)) (PreH29 : (k <= 200000)) (PreH30 : (1 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (1 <= un)) (PreH33 : (un <= n)) (PreH34 : (0 <= i)) (PreH35 : (i < n)) (PreH36 : (0 <= ans)) (PreH37 : (ans <= ((n * n ) * n ))) (PreH38 : (((@Zlength Z) (sorted)) = n)) (PreH39 : (((@Zlength Z) (keys)) = un)) (PreH40 : (((@Zlength Z) (tail)) = (n - un ))) (PreH41 : (((@Zlength Z) (left_data)) = un)) (PreH42 : (((@Zlength Z) (right_data)) = un)) (PreH43 : (Permutation values sorted )) (PreH44 : (increasing sorted )) (PreH45 : (UniqueKeys sorted keys )) (PreH46 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH47 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH48 : (0 <= ix)) (PreH49 : (ix < un)) (PreH50 : (KeyAt keys (Znth i values 0) ix )) (PreH51 : (CountingState k values i keys left_data right_data ans )) (PreH52 : (1 <= (Znth ix right_data 0))) (PreH53 : ((Znth ix right_data 0) <= (n - i ))) (PreH54 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH55 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((( &( "ri" ) )) # Int  |->_)
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (increasing keys ) ”
).

Definition solver_partial_solve_wit_28_pure_split_goal_1 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z)  (PreH1 : (ans <= INT64_MAX)) (PreH2 : (k <= INT64_MAX)) (PreH3 : (((Znth i values 0) ÷ k ) <= INT64_MAX)) (PreH4 : (((Znth i values 0) * k ) <= INT64_MAX)) (PreH5 : (ans >= INT64_MIN)) (PreH6 : (k >= INT64_MIN)) (PreH7 : (((Znth i values 0) ÷ k ) >= INT64_MIN)) (PreH8 : (((Znth i values 0) * k ) >= INT64_MIN)) (PreH9 : (ix <= INT_MAX)) (PreH10 : (i <= INT_MAX)) (PreH11 : (un <= INT_MAX)) (PreH12 : (n <= INT_MAX)) (PreH13 : (retval <= INT_MAX)) (PreH14 : (ix >= INT_MIN)) (PreH15 : (i >= INT_MIN)) (PreH16 : (un >= INT_MIN)) (PreH17 : (n >= INT_MIN)) (PreH18 : (retval >= INT_MIN)) (PreH19 : (0 <= retval)) (PreH20 : (retval <= un)) (PreH21 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH22 : (((Znth i values 0) % ( k ) ) = 0)) (PreH23 : (a <> 0)) (PreH24 : (vals <> 0)) (PreH25 : (left <> 0)) (PreH26 : (right <> 0)) (PreH27 : (n = ((@Zlength Z) (values)))) (PreH28 : (1 <= k)) (PreH29 : (k <= 200000)) (PreH30 : (1 <= n)) (PreH31 : (n <= 200000)) (PreH32 : (1 <= un)) (PreH33 : (un <= n)) (PreH34 : (0 <= i)) (PreH35 : (i < n)) (PreH36 : (0 <= ans)) (PreH37 : (ans <= ((n * n ) * n ))) (PreH38 : (((@Zlength Z) (sorted)) = n)) (PreH39 : (((@Zlength Z) (keys)) = un)) (PreH40 : (((@Zlength Z) (tail)) = (n - un ))) (PreH41 : (((@Zlength Z) (left_data)) = un)) (PreH42 : (((@Zlength Z) (right_data)) = un)) (PreH43 : (Permutation values sorted )) (PreH44 : (increasing sorted )) (PreH45 : (UniqueKeys sorted keys )) (PreH46 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH47 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH48 : (0 <= ix)) (PreH49 : (ix < un)) (PreH50 : (KeyAt keys (Znth i values 0) ix )) (PreH51 : (CountingState k values i keys left_data right_data ans )) (PreH52 : (1 <= (Znth ix right_data 0))) (PreH53 : ((Znth ix right_data 0) <= (n - i ))) (PreH54 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH55 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  ((( &( "ri" ) )) # Int  |->_)
  **  (Int64Array.seg vals 0 un keys )
  **  ((( &( "li" ) )) # Int  |-> retval)
  **  (Int64Array.full a n values )
  **  ((( &( "hi" ) )) # Int64  |-> ((Znth i values 0) * k ))
  **  ((( &( "lo" ) )) # Int64  |-> ((Znth i values 0) ÷ k ))
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  ((( &( "input" ) )) # Ptr  |-> input)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "vals" ) )) # Ptr  |-> vals)
  **  ((( &( "left" ) )) # Ptr  |-> left)
  **  ((( &( "right" ) )) # Ptr  |-> right)
  **  ((( &( "un" ) )) # Int  |-> un)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "ans" ) )) # Int64  |-> ans)
  **  ((( &( "ix" ) )) # Int  |-> ix)
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (increasing keys ) ”
.

Definition solver_partial_solve_wit_28_aux :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z)  (PreH1 : (0 <= retval)) (PreH2 : (retval <= un)) (PreH3 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH4 : (((Znth i values 0) % ( k ) ) = 0)) (PreH5 : (a <> 0)) (PreH6 : (vals <> 0)) (PreH7 : (left <> 0)) (PreH8 : (right <> 0)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (1 <= k)) (PreH11 : (k <= 200000)) (PreH12 : (1 <= n)) (PreH13 : (n <= 200000)) (PreH14 : (1 <= un)) (PreH15 : (un <= n)) (PreH16 : (0 <= i)) (PreH17 : (i < n)) (PreH18 : (0 <= ans)) (PreH19 : (ans <= ((n * n ) * n ))) (PreH20 : (((@Zlength Z) (sorted)) = n)) (PreH21 : (((@Zlength Z) (keys)) = un)) (PreH22 : (((@Zlength Z) (tail)) = (n - un ))) (PreH23 : (((@Zlength Z) (left_data)) = un)) (PreH24 : (((@Zlength Z) (right_data)) = un)) (PreH25 : (Permutation values sorted )) (PreH26 : (increasing sorted )) (PreH27 : (UniqueKeys sorted keys )) (PreH28 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH29 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH30 : (0 <= ix)) (PreH31 : (ix < un)) (PreH32 : (KeyAt keys (Znth i values 0) ix )) (PreH33 : (CountingState k values i keys left_data right_data ans )) (PreH34 : (1 <= (Znth ix right_data 0))) (PreH35 : ((Znth ix right_data 0) <= (n - i ))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH37 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (un = ((@Zlength Z) (keys))) ”
  &&  “ (0 <= un) ”
  &&  “ (un <= 200000) ”
  &&  “ (increasing keys ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_28 := solver_partial_solve_wit_28_pure -> solver_partial_solve_wit_28_aux.

Definition solver_partial_solve_wit_29 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval < un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((vals + (retval * sizeof(INT64)))) # Int64  |-> (Znth (retval - 0 ) keys 0))
  **  (Int64Array.missing_i vals retval 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_30 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 < un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((vals + (retval_2 * sizeof(INT64)))) # Int64  |-> (Znth (retval_2 - 0 ) keys 0))
  **  (Int64Array.missing_i vals retval_2 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
.

Definition solver_partial_solve_wit_31 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k )) ”
  &&  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (retval * sizeof(INT64)))) # Int64  |-> (Znth retval left_data 0))
  **  (Int64Array.missing_i left retval 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_32 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k )) ”
  &&  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((right + (retval_2 * sizeof(INT64)))) # Int64  |-> (Znth retval_2 ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) 0))
  **  (Int64Array.missing_i right retval_2 0 un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_33 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k )) ”
  &&  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix left_data 0))
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_34 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((Znth (retval_2 - 0 ) keys 0) = ((Znth i values 0) * k )) ”
  &&  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_35 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (retval_2 >= un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix left_data 0))
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_36 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval_2 >= un)) (PreH2 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH3 : (retval < un)) (PreH4 : (0 <= retval_2)) (PreH5 : (retval_2 <= un)) (PreH6 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH7 : (0 <= retval)) (PreH8 : (retval <= un)) (PreH9 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH10 : (((Znth i values 0) % ( k ) ) = 0)) (PreH11 : (a <> 0)) (PreH12 : (vals <> 0)) (PreH13 : (left <> 0)) (PreH14 : (right <> 0)) (PreH15 : (n = ((@Zlength Z) (values)))) (PreH16 : (1 <= k)) (PreH17 : (k <= 200000)) (PreH18 : (1 <= n)) (PreH19 : (n <= 200000)) (PreH20 : (1 <= un)) (PreH21 : (un <= n)) (PreH22 : (0 <= i)) (PreH23 : (i < n)) (PreH24 : (0 <= ans)) (PreH25 : (ans <= ((n * n ) * n ))) (PreH26 : (((@Zlength Z) (sorted)) = n)) (PreH27 : (((@Zlength Z) (keys)) = un)) (PreH28 : (((@Zlength Z) (tail)) = (n - un ))) (PreH29 : (((@Zlength Z) (left_data)) = un)) (PreH30 : (((@Zlength Z) (right_data)) = un)) (PreH31 : (Permutation values sorted )) (PreH32 : (increasing sorted )) (PreH33 : (UniqueKeys sorted keys )) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH36 : (0 <= ix)) (PreH37 : (ix < un)) (PreH38 : (KeyAt keys (Znth i values 0) ix )) (PreH39 : (CountingState k values i keys left_data right_data ans )) (PreH40 : (1 <= (Znth ix right_data 0))) (PreH41 : ((Znth ix right_data 0) <= (n - i ))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (retval_2 >= un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_37 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (retval >= un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix left_data 0))
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_38 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : (retval >= un)) (PreH2 : (0 <= retval_2)) (PreH3 : (retval_2 <= un)) (PreH4 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH5 : (0 <= retval)) (PreH6 : (retval <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH8 : (((Znth i values 0) % ( k ) ) = 0)) (PreH9 : (a <> 0)) (PreH10 : (vals <> 0)) (PreH11 : (left <> 0)) (PreH12 : (right <> 0)) (PreH13 : (n = ((@Zlength Z) (values)))) (PreH14 : (1 <= k)) (PreH15 : (k <= 200000)) (PreH16 : (1 <= n)) (PreH17 : (n <= 200000)) (PreH18 : (1 <= un)) (PreH19 : (un <= n)) (PreH20 : (0 <= i)) (PreH21 : (i < n)) (PreH22 : (0 <= ans)) (PreH23 : (ans <= ((n * n ) * n ))) (PreH24 : (((@Zlength Z) (sorted)) = n)) (PreH25 : (((@Zlength Z) (keys)) = un)) (PreH26 : (((@Zlength Z) (tail)) = (n - un ))) (PreH27 : (((@Zlength Z) (left_data)) = un)) (PreH28 : (((@Zlength Z) (right_data)) = un)) (PreH29 : (Permutation values sorted )) (PreH30 : (increasing sorted )) (PreH31 : (UniqueKeys sorted keys )) (PreH32 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH34 : (0 <= ix)) (PreH35 : (ix < un)) (PreH36 : (KeyAt keys (Znth i values 0) ix )) (PreH37 : (CountingState k values i keys left_data right_data ans )) (PreH38 : (1 <= (Znth ix right_data 0))) (PreH39 : ((Znth ix right_data 0) <= (n - i ))) (PreH40 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ (retval >= un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_39 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix left_data 0))
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_40 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k ))) (PreH2 : (retval < un)) (PreH3 : (0 <= retval_2)) (PreH4 : (retval_2 <= un)) (PreH5 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH6 : (0 <= retval)) (PreH7 : (retval <= un)) (PreH8 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH9 : (((Znth i values 0) % ( k ) ) = 0)) (PreH10 : (a <> 0)) (PreH11 : (vals <> 0)) (PreH12 : (left <> 0)) (PreH13 : (right <> 0)) (PreH14 : (n = ((@Zlength Z) (values)))) (PreH15 : (1 <= k)) (PreH16 : (k <= 200000)) (PreH17 : (1 <= n)) (PreH18 : (n <= 200000)) (PreH19 : (1 <= un)) (PreH20 : (un <= n)) (PreH21 : (0 <= i)) (PreH22 : (i < n)) (PreH23 : (0 <= ans)) (PreH24 : (ans <= ((n * n ) * n ))) (PreH25 : (((@Zlength Z) (sorted)) = n)) (PreH26 : (((@Zlength Z) (keys)) = un)) (PreH27 : (((@Zlength Z) (tail)) = (n - un ))) (PreH28 : (((@Zlength Z) (left_data)) = un)) (PreH29 : (((@Zlength Z) (right_data)) = un)) (PreH30 : (Permutation values sorted )) (PreH31 : (increasing sorted )) (PreH32 : (UniqueKeys sorted keys )) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH35 : (0 <= ix)) (PreH36 : (ix < un)) (PreH37 : (KeyAt keys (Znth i values 0) ix )) (PreH38 : (CountingState k values i keys left_data right_data ans )) (PreH39 : (1 <= (Znth ix right_data 0))) (PreH40 : ((Znth ix right_data 0) <= (n - i ))) (PreH41 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH42 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((Znth (retval - 0 ) keys 0) <> ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_41 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k )) ”
  &&  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix left_data 0))
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_42 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z) (retval: Z) (retval_2: Z)  (PreH1 : ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k ))) (PreH2 : (retval_2 < un)) (PreH3 : ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k ))) (PreH4 : (retval < un)) (PreH5 : (0 <= retval_2)) (PreH6 : (retval_2 <= un)) (PreH7 : (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 )) (PreH8 : (0 <= retval)) (PreH9 : (retval <= un)) (PreH10 : (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval )) (PreH11 : (((Znth i values 0) % ( k ) ) = 0)) (PreH12 : (a <> 0)) (PreH13 : (vals <> 0)) (PreH14 : (left <> 0)) (PreH15 : (right <> 0)) (PreH16 : (n = ((@Zlength Z) (values)))) (PreH17 : (1 <= k)) (PreH18 : (k <= 200000)) (PreH19 : (1 <= n)) (PreH20 : (n <= 200000)) (PreH21 : (1 <= un)) (PreH22 : (un <= n)) (PreH23 : (0 <= i)) (PreH24 : (i < n)) (PreH25 : (0 <= ans)) (PreH26 : (ans <= ((n * n ) * n ))) (PreH27 : (((@Zlength Z) (sorted)) = n)) (PreH28 : (((@Zlength Z) (keys)) = un)) (PreH29 : (((@Zlength Z) (tail)) = (n - un ))) (PreH30 : (((@Zlength Z) (left_data)) = un)) (PreH31 : (((@Zlength Z) (right_data)) = un)) (PreH32 : (Permutation values sorted )) (PreH33 : (increasing sorted )) (PreH34 : (UniqueKeys sorted keys )) (PreH35 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH36 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH37 : (0 <= ix)) (PreH38 : (ix < un)) (PreH39 : (KeyAt keys (Znth i values 0) ix )) (PreH40 : (CountingState k values i keys left_data right_data ans )) (PreH41 : (1 <= (Znth ix right_data 0))) (PreH42 : ((Znth ix right_data 0) <= (n - i ))) (PreH43 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH44 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
|--
  “ ((Znth (retval_2 - 0 ) keys 0) <> ((Znth i values 0) * k )) ”
  &&  “ (retval_2 < un) ”
  &&  “ ((Znth (retval - 0 ) keys 0) = ((Znth i values 0) ÷ k )) ”
  &&  “ (retval < un) ”
  &&  “ (0 <= retval_2) ”
  &&  “ (retval_2 <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) * k ) retval_2 ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= un) ”
  &&  “ (LowerBoundResult keys ((Znth i values 0) ÷ k ) retval ) ”
  &&  “ (((Znth i values 0) % ( k ) ) = 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_43 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
  **  (Int64Array.full left un left_data )
|--
  “ (((Znth i values 0) % ( k ) ) <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |-> (Znth ix left_data 0))
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_44 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (sorted: (@list Z)) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (a: Z) (vals: Z) (left: Z) (right: Z) (un: Z) (i: Z) (ans: Z) (ix: Z)  (PreH1 : (((Znth i values 0) % ( k ) ) <> 0)) (PreH2 : (a <> 0)) (PreH3 : (vals <> 0)) (PreH4 : (left <> 0)) (PreH5 : (right <> 0)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (1 <= k)) (PreH8 : (k <= 200000)) (PreH9 : (1 <= n)) (PreH10 : (n <= 200000)) (PreH11 : (1 <= un)) (PreH12 : (un <= n)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= ans)) (PreH16 : (ans <= ((n * n ) * n ))) (PreH17 : (((@Zlength Z) (sorted)) = n)) (PreH18 : (((@Zlength Z) (keys)) = un)) (PreH19 : (((@Zlength Z) (tail)) = (n - un ))) (PreH20 : (((@Zlength Z) (left_data)) = un)) (PreH21 : (((@Zlength Z) (right_data)) = un)) (PreH22 : (Permutation values sorted )) (PreH23 : (increasing sorted )) (PreH24 : (UniqueKeys sorted keys )) (PreH25 : forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000)))) (PreH26 : forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000)))) (PreH27 : (0 <= ix)) (PreH28 : (ix < un)) (PreH29 : (KeyAt keys (Znth i values 0) ix )) (PreH30 : (CountingState k values i keys left_data right_data ans )) (PreH31 : (1 <= (Znth ix right_data 0))) (PreH32 : ((Znth ix right_data 0) <= (n - i ))) (PreH33 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i)))) (PreH34 : forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i ))))),
  (Int64Array.full left un left_data )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
|--
  “ (((Znth i values 0) % ( k ) ) <> 0) ”
  &&  “ (a <> 0) ”
  &&  “ (vals <> 0) ”
  &&  “ (left <> 0) ”
  &&  “ (right <> 0) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 200000) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= un) ”
  &&  “ (un <= n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= ans) ”
  &&  “ (ans <= ((n * n ) * n )) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (UniqueKeys sorted keys ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> (((-1000000000) <= (Znth j values 0)) /\ ((Znth j values 0) <= 1000000000))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> (((-1000000000) <= (Znth j keys 0)) /\ ((Znth j keys 0) <= 1000000000))) ”
  &&  “ (0 <= ix) ”
  &&  “ (ix < un) ”
  &&  “ (KeyAt keys (Znth i values 0) ix ) ”
  &&  “ (CountingState k values i keys left_data right_data ans ) ”
  &&  “ (1 <= (Znth ix right_data 0)) ”
  &&  “ ((Znth ix right_data 0) <= (n - i )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j left_data 0)) /\ ((Znth j left_data 0) <= i))) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < un)) -> ((0 <= (Znth j right_data 0)) /\ ((Znth j right_data 0) <= (n - i )))) ”
  &&  (((left + (ix * sizeof(INT64)))) # Int64  |->_)
  **  (Int64Array.missing_i left ix 0 un left_data )
  **  (Int64Array.full a n values )
  **  (Int64Array.full right un ((@replace_Znth Z) (ix) (((Znth ix right_data 0) - 1 )) (right_data)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.seg vals 0 un keys )
  **  (Int64Array.seg vals un n tail )
.

Definition solver_partial_solve_wit_45 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (ans: Z) (un: Z) (a: Z) (vals: Z) (left: Z) (right: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (Spec k values ans )) (PreH3 : (((@Zlength Z) (keys)) = un)) (PreH4 : (((@Zlength Z) (tail)) = (n - un ))) (PreH5 : (((@Zlength Z) (left_data)) = un)) (PreH6 : (((@Zlength Z) (right_data)) = un)),
  (Int64Array.full input n values )
  **  (Int64Array.full a n values )
  **  (Int64Array.full vals n ((@app Z) (keys) (tail)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (Spec k values ans ) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  (Int64Array.full a ((@Zlength Z) (values)) values )
  **  (Int64Array.full input n values )
  **  (Int64Array.full vals n ((@app Z) (keys) (tail)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_46 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (ans: Z) (un: Z) (vals: Z) (left: Z) (right: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (Spec k values ans )) (PreH3 : (((@Zlength Z) (keys)) = un)) (PreH4 : (((@Zlength Z) (tail)) = (n - un ))) (PreH5 : (((@Zlength Z) (left_data)) = un)) (PreH6 : (((@Zlength Z) (right_data)) = un)),
  (Int64Array.full input n values )
  **  (Int64Array.full vals n ((@app Z) (keys) (tail)) )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (Spec k values ans ) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  (Int64Array.full vals ((@Zlength Z) (values)) ((@app Z) (keys) (tail)) )
  **  (Int64Array.full input n values )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_47 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (ans: Z) (un: Z) (left: Z) (right: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (Spec k values ans )) (PreH3 : (((@Zlength Z) (keys)) = un)) (PreH4 : (((@Zlength Z) (tail)) = (n - un ))) (PreH5 : (((@Zlength Z) (left_data)) = un)) (PreH6 : (((@Zlength Z) (right_data)) = un)),
  (Int64Array.full input n values )
  **  (Int64Array.full left un left_data )
  **  (Int64Array.full right un right_data )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (Spec k values ans ) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  (Int64Array.full left ((@Zlength Z) (keys)) left_data )
  **  (Int64Array.full input n values )
  **  (Int64Array.full right un right_data )
.

Definition solver_partial_solve_wit_48 :=
forall (values: (@list Z)) (input: Z) (n: Z) (k: Z) (keys: (@list Z)) (tail: (@list Z)) (left_data: (@list Z)) (right_data: (@list Z)) (ans: Z) (un: Z) (right: Z)  (PreH1 : (n = ((@Zlength Z) (values)))) (PreH2 : (Spec k values ans )) (PreH3 : (((@Zlength Z) (keys)) = un)) (PreH4 : (((@Zlength Z) (tail)) = (n - un ))) (PreH5 : (((@Zlength Z) (left_data)) = un)) (PreH6 : (((@Zlength Z) (right_data)) = un)),
  (Int64Array.full input n values )
  **  (Int64Array.full right un right_data )
|--
  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (Spec k values ans ) ”
  &&  “ (((@Zlength Z) (keys)) = un) ”
  &&  “ (((@Zlength Z) (tail)) = (n - un )) ”
  &&  “ (((@Zlength Z) (left_data)) = un) ”
  &&  “ (((@Zlength Z) (right_data)) = un) ”
  &&  (Int64Array.full right ((@Zlength Z) (keys)) right_data )
  **  (Int64Array.full input n values )
.

Module Type VC_Correct.


Axiom proof_of_cmp_ll_safety_wit_1 : cmp_ll_safety_wit_1.
Axiom proof_of_cmp_ll_safety_wit_2 : cmp_ll_safety_wit_2.
Axiom proof_of_cmp_ll_safety_wit_3 : cmp_ll_safety_wit_3.
Axiom proof_of_cmp_ll_safety_wit_4 : cmp_ll_safety_wit_4.
Axiom proof_of_cmp_ll_return_wit_1 : cmp_ll_return_wit_1.
Axiom proof_of_cmp_ll_return_wit_2 : cmp_ll_return_wit_2.
Axiom proof_of_cmp_ll_return_wit_3 : cmp_ll_return_wit_3.
Axiom proof_of_lower_bound_ll_safety_wit_1 : lower_bound_ll_safety_wit_1.
Axiom proof_of_lower_bound_ll_safety_wit_2 : lower_bound_ll_safety_wit_2.
Axiom proof_of_lower_bound_ll_safety_wit_3 : lower_bound_ll_safety_wit_3.
Axiom proof_of_lower_bound_ll_safety_wit_4 : lower_bound_ll_safety_wit_4.
Axiom proof_of_lower_bound_ll_safety_wit_5 : lower_bound_ll_safety_wit_5.
Axiom proof_of_lower_bound_ll_safety_wit_6 : lower_bound_ll_safety_wit_6.
Axiom proof_of_lower_bound_ll_entail_wit_1 : lower_bound_ll_entail_wit_1.
Axiom proof_of_lower_bound_ll_entail_wit_2 : lower_bound_ll_entail_wit_2.
Axiom proof_of_lower_bound_ll_entail_wit_3_1 : lower_bound_ll_entail_wit_3_1.
Axiom proof_of_lower_bound_ll_entail_wit_3_2 : lower_bound_ll_entail_wit_3_2.
Axiom proof_of_lower_bound_ll_return_wit_1 : lower_bound_ll_return_wit_1.
Axiom proof_of_lower_bound_ll_partial_solve_wit_1 : lower_bound_ll_partial_solve_wit_1.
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
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_safety_wit_14 : solver_safety_wit_14.
Axiom proof_of_solver_safety_wit_15 : solver_safety_wit_15.
Axiom proof_of_solver_safety_wit_16 : solver_safety_wit_16.
Axiom proof_of_solver_safety_wit_17 : solver_safety_wit_17.
Axiom proof_of_solver_safety_wit_18 : solver_safety_wit_18.
Axiom proof_of_solver_safety_wit_19 : solver_safety_wit_19.
Axiom proof_of_solver_safety_wit_20 : solver_safety_wit_20.
Axiom proof_of_solver_safety_wit_21 : solver_safety_wit_21.
Axiom proof_of_solver_safety_wit_22 : solver_safety_wit_22.
Axiom proof_of_solver_safety_wit_23 : solver_safety_wit_23.
Axiom proof_of_solver_safety_wit_24 : solver_safety_wit_24.
Axiom proof_of_solver_safety_wit_25 : solver_safety_wit_25.
Axiom proof_of_solver_safety_wit_26 : solver_safety_wit_26.
Axiom proof_of_solver_safety_wit_27 : solver_safety_wit_27.
Axiom proof_of_solver_safety_wit_28 : solver_safety_wit_28.
Axiom proof_of_solver_safety_wit_29 : solver_safety_wit_29.
Axiom proof_of_solver_safety_wit_30 : solver_safety_wit_30.
Axiom proof_of_solver_safety_wit_31 : solver_safety_wit_31.
Axiom proof_of_solver_safety_wit_32 : solver_safety_wit_32.
Axiom proof_of_solver_safety_wit_33 : solver_safety_wit_33.
Axiom proof_of_solver_safety_wit_34 : solver_safety_wit_34.
Axiom proof_of_solver_safety_wit_35 : solver_safety_wit_35.
Axiom proof_of_solver_safety_wit_36 : solver_safety_wit_36.
Axiom proof_of_solver_safety_wit_37 : solver_safety_wit_37.
Axiom proof_of_solver_safety_wit_38 : solver_safety_wit_38.
Axiom proof_of_solver_safety_wit_39 : solver_safety_wit_39.
Axiom proof_of_solver_safety_wit_40 : solver_safety_wit_40.
Axiom proof_of_solver_safety_wit_41 : solver_safety_wit_41.
Axiom proof_of_solver_safety_wit_42 : solver_safety_wit_42.
Axiom proof_of_solver_safety_wit_43 : solver_safety_wit_43.
Axiom proof_of_solver_safety_wit_44 : solver_safety_wit_44.
Axiom proof_of_solver_safety_wit_45 : solver_safety_wit_45.
Axiom proof_of_solver_safety_wit_46 : solver_safety_wit_46.
Axiom proof_of_solver_safety_wit_47 : solver_safety_wit_47.
Axiom proof_of_solver_safety_wit_48 : solver_safety_wit_48.
Axiom proof_of_solver_safety_wit_49 : solver_safety_wit_49.
Axiom proof_of_solver_safety_wit_50 : solver_safety_wit_50.
Axiom proof_of_solver_safety_wit_51 : solver_safety_wit_51.
Axiom proof_of_solver_safety_wit_52 : solver_safety_wit_52.
Axiom proof_of_solver_safety_wit_53 : solver_safety_wit_53.
Axiom proof_of_solver_safety_wit_54 : solver_safety_wit_54.
Axiom proof_of_solver_safety_wit_55 : solver_safety_wit_55.
Axiom proof_of_solver_safety_wit_56 : solver_safety_wit_56.
Axiom proof_of_solver_safety_wit_57 : solver_safety_wit_57.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_entail_wit_3 : solver_entail_wit_3.
Axiom proof_of_solver_entail_wit_4 : solver_entail_wit_4.
Axiom proof_of_solver_entail_wit_5_1 : solver_entail_wit_5_1.
Axiom proof_of_solver_entail_wit_5_2 : solver_entail_wit_5_2.
Axiom proof_of_solver_entail_wit_5_3 : solver_entail_wit_5_3.
Axiom proof_of_solver_entail_wit_6 : solver_entail_wit_6.
Axiom proof_of_solver_entail_wit_7 : solver_entail_wit_7.
Axiom proof_of_solver_entail_wit_8 : solver_entail_wit_8.
Axiom proof_of_solver_entail_wit_9 : solver_entail_wit_9.
Axiom proof_of_solver_entail_wit_10 : solver_entail_wit_10.
Axiom proof_of_solver_entail_wit_11 : solver_entail_wit_11.
Axiom proof_of_solver_entail_wit_12_1 : solver_entail_wit_12_1.
Axiom proof_of_solver_entail_wit_12_2 : solver_entail_wit_12_2.
Axiom proof_of_solver_entail_wit_12_3 : solver_entail_wit_12_3.
Axiom proof_of_solver_entail_wit_12_4 : solver_entail_wit_12_4.
Axiom proof_of_solver_entail_wit_12_5 : solver_entail_wit_12_5.
Axiom proof_of_solver_entail_wit_12_6 : solver_entail_wit_12_6.
Axiom proof_of_solver_entail_wit_13 : solver_entail_wit_13.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.
Axiom proof_of_solver_partial_solve_wit_6 : solver_partial_solve_wit_6.
Axiom proof_of_solver_partial_solve_wit_7 : solver_partial_solve_wit_7.
Axiom proof_of_solver_partial_solve_wit_8 : solver_partial_solve_wit_8.
Axiom proof_of_solver_partial_solve_wit_9 : solver_partial_solve_wit_9.
Axiom proof_of_solver_partial_solve_wit_10 : solver_partial_solve_wit_10.
Axiom proof_of_solver_partial_solve_wit_11 : solver_partial_solve_wit_11.
Axiom proof_of_solver_partial_solve_wit_12 : solver_partial_solve_wit_12.
Axiom proof_of_solver_partial_solve_wit_13 : solver_partial_solve_wit_13.
Axiom proof_of_solver_partial_solve_wit_14 : solver_partial_solve_wit_14.
Axiom proof_of_solver_partial_solve_wit_15 : solver_partial_solve_wit_15.
Axiom proof_of_solver_partial_solve_wit_16 : solver_partial_solve_wit_16.
Axiom proof_of_solver_partial_solve_wit_17_pure : solver_partial_solve_wit_17_pure.
Axiom proof_of_solver_partial_solve_wit_17 : solver_partial_solve_wit_17.
Axiom proof_of_solver_partial_solve_wit_18 : solver_partial_solve_wit_18.
Axiom proof_of_solver_partial_solve_wit_19 : solver_partial_solve_wit_19.
Axiom proof_of_solver_partial_solve_wit_20 : solver_partial_solve_wit_20.
Axiom proof_of_solver_partial_solve_wit_21_pure : solver_partial_solve_wit_21_pure.
Axiom proof_of_solver_partial_solve_wit_21 : solver_partial_solve_wit_21.
Axiom proof_of_solver_partial_solve_wit_22 : solver_partial_solve_wit_22.
Axiom proof_of_solver_partial_solve_wit_23 : solver_partial_solve_wit_23.
Axiom proof_of_solver_partial_solve_wit_24 : solver_partial_solve_wit_24.
Axiom proof_of_solver_partial_solve_wit_25 : solver_partial_solve_wit_25.
Axiom proof_of_solver_partial_solve_wit_26 : solver_partial_solve_wit_26.
Axiom proof_of_solver_partial_solve_wit_27_pure : solver_partial_solve_wit_27_pure.
Axiom proof_of_solver_partial_solve_wit_27 : solver_partial_solve_wit_27.
Axiom proof_of_solver_partial_solve_wit_28_pure : solver_partial_solve_wit_28_pure.
Axiom proof_of_solver_partial_solve_wit_28 : solver_partial_solve_wit_28.
Axiom proof_of_solver_partial_solve_wit_29 : solver_partial_solve_wit_29.
Axiom proof_of_solver_partial_solve_wit_30 : solver_partial_solve_wit_30.
Axiom proof_of_solver_partial_solve_wit_31 : solver_partial_solve_wit_31.
Axiom proof_of_solver_partial_solve_wit_32 : solver_partial_solve_wit_32.
Axiom proof_of_solver_partial_solve_wit_33 : solver_partial_solve_wit_33.
Axiom proof_of_solver_partial_solve_wit_34 : solver_partial_solve_wit_34.
Axiom proof_of_solver_partial_solve_wit_35 : solver_partial_solve_wit_35.
Axiom proof_of_solver_partial_solve_wit_36 : solver_partial_solve_wit_36.
Axiom proof_of_solver_partial_solve_wit_37 : solver_partial_solve_wit_37.
Axiom proof_of_solver_partial_solve_wit_38 : solver_partial_solve_wit_38.
Axiom proof_of_solver_partial_solve_wit_39 : solver_partial_solve_wit_39.
Axiom proof_of_solver_partial_solve_wit_40 : solver_partial_solve_wit_40.
Axiom proof_of_solver_partial_solve_wit_41 : solver_partial_solve_wit_41.
Axiom proof_of_solver_partial_solve_wit_42 : solver_partial_solve_wit_42.
Axiom proof_of_solver_partial_solve_wit_43 : solver_partial_solve_wit_43.
Axiom proof_of_solver_partial_solve_wit_44 : solver_partial_solve_wit_44.
Axiom proof_of_solver_partial_solve_wit_45 : solver_partial_solve_wit_45.
Axiom proof_of_solver_partial_solve_wit_46 : solver_partial_solve_wit_46.
Axiom proof_of_solver_partial_solve_wit_47 : solver_partial_solve_wit_47.
Axiom proof_of_solver_partial_solve_wit_48 : solver_partial_solve_wit_48.

End VC_Correct.
