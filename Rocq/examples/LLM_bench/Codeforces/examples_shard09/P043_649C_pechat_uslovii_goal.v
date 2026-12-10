From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P043_649C_pechat_uslovii_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64; i64], i32)%ctype :=
  fun F =>
ALL (page_counts: (@list Z)),
HoareFun ([ * i32; i32; i64; i64], i32)%ctype
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) =>
  (“ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000))) ”
  &&  “ (n = ((@Zlength Z) (page_counts))) ”
  &&  (IntArray.full a n page_counts )))
  (fun '((_ as a), ((_ as n), ((_ as x), (_ as y)))) retval =>
  (EX (pages_after: (@list Z)) ,
  “ (Spec page_counts x y retval ) ”
  &&  “ (Permutation page_counts pages_after ) ”
  &&  (IntArray.full a n pages_after )))
  F.
End solver.
Module quicksort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (l: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as arr), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  (IntArray.full arr n l )))
  (fun '((_ as arr), (_ as n)) (_ : unit) =>
  (EX (l1: (@list Z)) ,
  “ (Permutation l l1 ) ”
  &&  “ (mono_nondec l1 ) ”
  &&  (IntArray.full arr n l1 )))
  F.
End quicksort.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End quicksort.
End FnPtrSpec.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  ((( &( "served" ) )) # Int  |->_)
  **  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "served" ) )) # Int  |-> 0)
  **  (IntArray.full a n l1 )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "x" ) )) # Int64  |-> x)
  **  ((( &( "y" ) )) # Int64  |-> y)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (sorted_pages)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : (0 <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : (0 <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages )) (PreH14 : (mono_nondec sorted_pages )) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |->_)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_4 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (sorted_pages)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : (0 <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : (0 <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages )) (PreH14 : (mono_nondec sorted_pages )) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |->_)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_5 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((x_2 - x_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x_2 - x_2 )) ”
.

Definition solver_safety_wit_6 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) )) ”
) \/
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) )) ”
).

Definition solver_safety_wit_6_split_goal_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_6_split_goal_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> x_2)
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((INT64_MIN) <= (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) )) ”
.

Definition solver_safety_wit_7 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i sorted_pages 0) - (2 * x_2 ) )) ”
) \/
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i sorted_pages 0) - (2 * x_2 ) )) ”
).

Definition solver_safety_wit_7_split_goal_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_7_split_goal_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((INT64_MIN) <= ((Znth i sorted_pages 0) - (2 * x_2 ) )) ”
.

Definition solver_safety_wit_8 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((2 * x_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * x_2 )) ”
) \/
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((2 * x_2 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * x_2 )) ”
).

Definition solver_safety_wit_8_split_goal_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((2 * x_2 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_8_split_goal_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((INT64_MIN) <= (2 * x_2 )) ”
.

Definition solver_safety_wit_9 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_10 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) )) ”
) \/
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) )) ”
).

Definition solver_safety_wit_10_split_goal_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_10_split_goal_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((INT64_MIN) <= ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) )) ”
.

Definition solver_safety_wit_11 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((2 * ((Znth i sorted_pages 0) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * ((Znth i sorted_pages 0) ÷ 2 ) )) ”
) \/
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((2 * ((Znth i sorted_pages 0) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * ((Znth i sorted_pages 0) ÷ 2 ) )) ”
).

Definition solver_safety_wit_11_split_goal_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((2 * ((Znth i sorted_pages 0) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_11_split_goal_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((INT64_MIN) <= (2 * ((Znth i sorted_pages 0) ÷ 2 ) )) ”
.

Definition solver_safety_wit_12 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> (Znth i sorted_pages 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_13 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_14 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted_pages)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (served = i)) (PreH9 : (0 <= x_2)) (PreH10 : (x_2 <= x)) (PreH11 : (0 <= y_2)) (PreH12 : (y_2 <= y)) (PreH13 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH14 : (Permutation page_counts sorted_pages )) (PreH15 : (mono_nondec sorted_pages )) (PreH16 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_15 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) )) ”
.

Definition solver_safety_wit_16 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) )) ”
.

Definition solver_safety_wit_17 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_18 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_19 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_20 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) = 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_21 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - x_2 ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ False ”
.

Definition solver_safety_wit_22 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 )) ”
.

Definition solver_safety_wit_23 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_24 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ))
|--
  “ ((served + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (served + 1 )) ”
.

Definition solver_safety_wit_25 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_26 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ))
|--
  “ ((served + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (served + 1 )) ”
.

Definition solver_safety_wit_27 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_28 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((served + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (served + 1 )) ”
.

Definition solver_safety_wit_29 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_30 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((served + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (served + 1 )) ”
.

Definition solver_safety_wit_31 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> x_2)
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * x_2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_32 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((served + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (served + 1 )) ”
.

Definition solver_safety_wit_33 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((( &( "use" ) )) # Int64  |-> ((Znth i sorted_pages 0) ÷ 2 ))
  **  (IntArray.full a n sorted_pages )
  **  ((( &( "pages" ) )) # Int64  |-> ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> served)
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_34 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_35 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_36 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_37 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_38 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_39 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_40 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_41 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - x_2 ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_42 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_43 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "served" ) )) # Int  |-> (served + 1 ))
  **  ((( &( "x" ) )) # Int64  |-> (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ))
  **  ((( &( "y" ) )) # Int64  |-> y_2)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  (IntArray.full a n l1 )
|--
  EX (sorted_pages: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages)) = n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= x) ”
  &&  “ (x <= x) ”
  &&  “ (0 <= y) ”
  &&  “ (y <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages ) ”
  &&  “ (mono_nondec sorted_pages ) ”
  &&  “ (PrefixResourceState sorted_pages x y 0 x y ) ”
  &&  (IntArray.full a n sorted_pages )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  TT && emp 
|--
  “ (PrefixResourceState l1 x y 0 x y ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= 10000))) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  (PrefixResourceState l1 x y 0 x y )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= 10000)))
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (l1: (@list Z))  (PreH1 : (Permutation page_counts l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (x >= 0)) (PreH4 : (y >= 0)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH8 : (n = ((@Zlength Z) (page_counts)))),
  (((@Zlength Z) (l1)) = n)
.

Definition solver_entail_wit_2_1 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((served + 1 ) = (i + 1 )) ”
  &&  “ (0 <= (x_2 - x_2 )) ”
  &&  “ ((x_2 - x_2 ) <= x) ”
  &&  “ (0 <= (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) )) ”
  &&  “ ((y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ) <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages_2 0)) /\ ((Znth j sorted_pages_2 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  “ (mono_nondec sorted_pages_2 ) ”
  &&  “ (PrefixResourceState sorted_pages_2 x y (i + 1 ) (x_2 - x_2 ) (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ) ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - x_2 ) (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - x_2 ) (y_2 - ((Znth i sorted_pages 0) - (2 * x_2 ) ) ) )
.

Definition solver_entail_wit_2_2 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((served + 1 ) = (i + 1 )) ”
  &&  “ (0 <= (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) )) ”
  &&  “ ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= x) ”
  &&  “ (0 <= (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) )) ”
  &&  “ ((y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ) <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages_2 0)) /\ ((Znth j sorted_pages_2 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  “ (mono_nondec sorted_pages_2 ) ”
  &&  “ (PrefixResourceState sorted_pages_2 x y (i + 1 ) (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ) ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ) ) ”
  &&  “ ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= x) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) (y_2 - ((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) ) )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= y_2)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH3 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH4 : (i < n)) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (((@Zlength Z) (sorted_pages)) = n)) (PreH8 : (0 <= i)) (PreH9 : (i <= n)) (PreH10 : (served = i)) (PreH11 : (0 <= x_2)) (PreH12 : (x_2 <= x)) (PreH13 : (0 <= y_2)) (PreH14 : (y_2 <= y)) (PreH15 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH16 : (Permutation page_counts sorted_pages )) (PreH17 : (mono_nondec sorted_pages )) (PreH18 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= x)
.

Definition solver_entail_wit_2_3 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((served + 1 ) = (i + 1 )) ”
  &&  “ (0 <= ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 )) ”
  &&  “ (((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) <= x) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages_2 0)) /\ ((Znth j sorted_pages_2 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  “ (mono_nondec sorted_pages_2 ) ”
  &&  “ (PrefixResourceState sorted_pages_2 x y (i + 1 ) ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) y_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1 ) ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) y_2 ) ”
  &&  “ (((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) <= x) ”
  &&  emp
).

Definition solver_entail_wit_2_3_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (PrefixResourceState sorted_pages x y (i + 1 ) ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) y_2 )
.

Definition solver_entail_wit_2_3_split_goal_2 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) > 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) - 1 ) <= x)
.

Definition solver_entail_wit_2_4 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((served + 1 ) = (i + 1 )) ”
  &&  “ (0 <= (x_2 - x_2 )) ”
  &&  “ ((x_2 - x_2 ) <= x) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages_2 0)) /\ ((Znth j sorted_pages_2 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  “ (mono_nondec sorted_pages_2 ) ”
  &&  “ (PrefixResourceState sorted_pages_2 x y (i + 1 ) (x_2 - x_2 ) y_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - x_2 ) y_2 ) ”
  &&  emp
).

Definition solver_entail_wit_2_4_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - x_2 ) y_2 )
.

Definition solver_entail_wit_2_5 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages_2)) = n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ ((served + 1 ) = (i + 1 )) ”
  &&  “ (0 <= (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) )) ”
  &&  “ ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= x) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages_2 0)) /\ ((Znth j sorted_pages_2 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  “ (mono_nondec sorted_pages_2 ) ”
  &&  “ (PrefixResourceState sorted_pages_2 x y (i + 1 ) (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) y_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) y_2 ) ”
  &&  emp
).

Definition solver_entail_wit_2_5_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH3 : (i < n)) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted_pages)) = n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : (served = i)) (PreH10 : (0 <= x_2)) (PreH11 : (x_2 <= x)) (PreH12 : (0 <= y_2)) (PreH13 : (y_2 <= y)) (PreH14 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH15 : (Permutation page_counts sorted_pages )) (PreH16 : (mono_nondec sorted_pages )) (PreH17 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (PrefixResourceState sorted_pages x y (i + 1 ) (x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) y_2 )
.

Definition solver_entail_wit_3_1 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (sorted_pages)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : (0 <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : (0 <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages )) (PreH14 : (mono_nondec sorted_pages )) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (0 <= served) ”
  &&  “ (served <= n) ”
  &&  “ (Spec page_counts x y served ) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (sorted_pages)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : (0 <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : (0 <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages )) (PreH14 : (mono_nondec sorted_pages )) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (Spec page_counts x y i ) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (sorted_pages)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : (0 <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : (0 <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages )) (PreH14 : (mono_nondec sorted_pages )) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (Spec page_counts x y i )
.

Definition solver_entail_wit_3_2 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <> 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (0 <= served) ”
  &&  “ (served <= n) ”
  &&  “ (Spec page_counts x y served ) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <> 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (Spec page_counts x y i ) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) <> 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (Spec page_counts x y i )
.

Definition solver_entail_wit_3_3 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <> 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (0 <= served) ”
  &&  “ (served <= n) ”
  &&  “ (Spec page_counts x y served ) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <> 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (Spec page_counts x y i ) ”
  &&  emp
).

Definition solver_entail_wit_3_3_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) <> 1)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH4 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH5 : (i < n)) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : (((@Zlength Z) (sorted_pages)) = n)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : (served = i)) (PreH12 : (0 <= x_2)) (PreH13 : (x_2 <= x)) (PreH14 : (0 <= y_2)) (PreH15 : (y_2 <= y)) (PreH16 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH17 : (Permutation page_counts sorted_pages )) (PreH18 : (mono_nondec sorted_pages )) (PreH19 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (Spec page_counts x y i )
.

Definition solver_entail_wit_3_4 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - x_2 ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (0 <= served) ”
  &&  “ (served <= n) ”
  &&  “ (Spec page_counts x y served ) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - x_2 ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (Spec page_counts x y i ) ”
  &&  emp
).

Definition solver_entail_wit_3_4_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - x_2 ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * x_2 ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) > x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (Spec page_counts x y i )
.

Definition solver_entail_wit_3_5 :=
(
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  EX (sorted_pages_2: (@list Z)) ,
  “ (0 <= served) ”
  &&  “ (served <= n) ”
  &&  “ (Spec page_counts x y served ) ”
  &&  “ (Permutation page_counts sorted_pages_2 ) ”
  &&  (IntArray.full a n sorted_pages_2 )
) \/
(
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  TT && emp 
|--
  “ (Spec page_counts x y i ) ”
  &&  emp
).

Definition solver_entail_wit_3_5_split_goal_1 :=
forall (page_counts: (@list Z)) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : ((x_2 - ((Znth i sorted_pages 0) ÷ 2 ) ) <= 0)) (PreH2 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) = 1)) (PreH3 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > y_2)) (PreH4 : (((Znth i sorted_pages 0) - (2 * ((Znth i sorted_pages 0) ÷ 2 ) ) ) > 0)) (PreH5 : (((Znth i sorted_pages 0) ÷ 2 ) <= x_2)) (PreH6 : (i < n)) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (((@Zlength Z) (sorted_pages)) = n)) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (served = i)) (PreH13 : (0 <= x_2)) (PreH14 : (x_2 <= x)) (PreH15 : (0 <= y_2)) (PreH16 : (y_2 <= y)) (PreH17 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH18 : (Permutation page_counts sorted_pages )) (PreH19 : (mono_nondec sorted_pages )) (PreH20 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (Spec page_counts x y i )
.

Definition solver_return_wit_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (served: Z)  (PreH1 : (0 <= served)) (PreH2 : (served <= n)) (PreH3 : (Spec page_counts x y served )) (PreH4 : (Permutation page_counts sorted_pages )),
  (IntArray.full a n sorted_pages )
|--
  EX (pages_after: (@list Z)) ,
  “ (Spec page_counts x y served ) ”
  &&  “ (Permutation page_counts pages_after ) ”
  &&  (IntArray.full a n pages_after )
.

Definition solver_partial_solve_wit_1 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z)  (PreH1 : (x >= 0)) (PreH2 : (y >= 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000)))) (PreH6 : (n = ((@Zlength Z) (page_counts)))),
  (IntArray.full a n page_counts )
|--
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (x >= 0) ”
  &&  “ (y >= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i page_counts 0)) /\ ((Znth i page_counts 0) <= 10000))) ”
  &&  “ (n = ((@Zlength Z) (page_counts))) ”
  &&  (IntArray.full a n page_counts )
.

Definition solver_partial_solve_wit_2 :=
forall (page_counts: (@list Z)) (a: Z) (n: Z) (x: Z) (y: Z) (sorted_pages: (@list Z)) (i: Z) (served: Z) (x_2: Z) (y_2: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (((@Zlength Z) (sorted_pages)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (served = i)) (PreH8 : (0 <= x_2)) (PreH9 : (x_2 <= x)) (PreH10 : (0 <= y_2)) (PreH11 : (y_2 <= y)) (PreH12 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000)))) (PreH13 : (Permutation page_counts sorted_pages )) (PreH14 : (mono_nondec sorted_pages )) (PreH15 : (PrefixResourceState sorted_pages x y i x_2 y_2 )),
  (IntArray.full a n sorted_pages )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_pages)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (served = i) ”
  &&  “ (0 <= x_2) ”
  &&  “ (x_2 <= x) ”
  &&  “ (0 <= y_2) ”
  &&  “ (y_2 <= y) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_pages 0)) /\ ((Znth j sorted_pages 0) <= 10000))) ”
  &&  “ (Permutation page_counts sorted_pages ) ”
  &&  “ (mono_nondec sorted_pages ) ”
  &&  “ (PrefixResourceState sorted_pages x y i x_2 y_2 ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted_pages 0))
  **  (IntArray.missing_i a i 0 n sorted_pages )
.

Module Type VC_Correct.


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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_entail_wit_2_3 : solver_entail_wit_2_3.
Axiom proof_of_solver_entail_wit_2_4 : solver_entail_wit_2_4.
Axiom proof_of_solver_entail_wit_2_5 : solver_entail_wit_2_5.
Axiom proof_of_solver_entail_wit_3_1 : solver_entail_wit_3_1.
Axiom proof_of_solver_entail_wit_3_2 : solver_entail_wit_3_2.
Axiom proof_of_solver_entail_wit_3_3 : solver_entail_wit_3_3.
Axiom proof_of_solver_entail_wit_3_4 : solver_entail_wit_3_4.
Axiom proof_of_solver_entail_wit_3_5 : solver_entail_wit_3_5.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.

End VC_Correct.
