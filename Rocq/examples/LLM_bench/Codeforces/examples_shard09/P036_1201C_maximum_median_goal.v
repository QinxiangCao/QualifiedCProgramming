From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import AUXLib.MonotonicList.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64], i64)%ctype :=
  fun F =>
ALL (values: (@list Z)),
HoareFun ([ * i32; i32; i64], i64)%ctype
  (fun '((_ as a), ((_ as n), (_ as k))) =>
  (“ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )))
  (fun '((_ as a), ((_ as n), (_ as k))) retval =>
  (EX (a_after: (@list Z)) ,
  “ (Spec k values retval ) ”
  &&  “ (Permutation values a_after ) ”
  &&  (IntArray.full a n a_after )))
  F.
End solver.
Module cost.
Definition default : naive_C_Rules.Spec ([ * i32; i32; i64], i64)%ctype :=
  fun F =>
ALL (sorted: (@list Z)),
HoareFun ([ * i32; i32; i64], i64)%ctype
  (fun '((_ as a), ((_ as n), (_ as m))) =>
  (“ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000))) ”
  &&  (IntArray.full a n sorted )))
  (fun '((_ as a), ((_ as n), (_ as m))) retval =>
  (“ (retval = (MedianRaiseCost (sorted) (m))) ”
  &&  (IntArray.full a n sorted )))
  F.
End cost.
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
Module cost.
Definition default : Assertion :=
  func_ptr_spec ( &( "cost" ) ) Specs.cost.default.
End cost.
Module quicksort.
Definition default : Assertion :=
  func_ptr_spec ( &( "quicksort" ) ) Specs.quicksort.default.
End quicksort.
End FnPtrSpec.

(*----- Function cost -----*)

Definition cost_safety_wit_1 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  ((( &( "need" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  (IntArray.full a n sorted )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition cost_safety_wit_2 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  (IntArray.full a n sorted )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition cost_safety_wit_3 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "need" ) )) # Int64  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  (IntArray.full a n sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition cost_safety_wit_4 :=
(
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((need + (m - (Znth i sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (need + (m - (Znth i sorted 0) ) )) ”
) \/
(
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((need + (m - (Znth i sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (need + (m - (Znth i sorted 0) ) )) ”
).

Definition cost_safety_wit_4_split_goal_1 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((need + (m - (Znth i sorted 0) ) ) <= INT64_MAX) ”
.

Definition cost_safety_wit_4_split_goal_2 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((INT64_MIN) <= (need + (m - (Znth i sorted 0) ) )) ”
.

Definition cost_safety_wit_5 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> need)
|--
  “ ((m - (Znth i sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (m - (Znth i sorted 0) )) ”
.

Definition cost_safety_wit_6 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> (need + (m - (Znth i sorted 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition cost_safety_wit_7 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int64  |-> m)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "need" ) )) # Int64  |-> (need + (m - (Znth i sorted 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition cost_entail_wit_1 :=
(
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  (IntArray.full a n sorted )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  “ ((n ÷ 2 ) <= (n ÷ 2 )) ”
  &&  “ ((n ÷ 2 ) <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (((n ÷ 2 ) - (n ÷ 2 ) ) * 2000000000 )) ”
  &&  “ (MedianCostPrefix sorted m (n ÷ 2 ) 0 ) ”
  &&  (IntArray.full a n sorted )
) \/
(
forall (sorted: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  TT && emp 
|--
  “ (MedianCostPrefix sorted m (n ÷ 2 ) 0 ) ”
  &&  “ ((n ÷ 2 ) <= n) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  emp
).

Definition cost_entail_wit_1_split_goal_1 :=
forall (sorted: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  (MedianCostPrefix sorted m (n ÷ 2 ) 0 )
.

Definition cost_entail_wit_1_split_goal_2 :=
forall (sorted: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  ((n ÷ 2 ) <= n)
.

Definition cost_entail_wit_1_split_goal_3 :=
forall (sorted: (@list Z)) (n: Z) (m: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000)))),
  (0 <= (n ÷ 2 ))
.

Definition cost_entail_wit_2 :=
(
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((n ÷ 2 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (need + (m - (Znth i sorted 0) ) )) ”
  &&  “ ((need + (m - (Znth i sorted 0) ) ) <= (((i + 1 ) - (n ÷ 2 ) ) * 2000000000 )) ”
  &&  “ (MedianCostPrefix sorted m (i + 1 ) (need + (m - (Znth i sorted 0) ) ) ) ”
  &&  (IntArray.full a n sorted )
) \/
(
forall (sorted: (@list Z)) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  TT && emp 
|--
  “ (MedianCostPrefix sorted m (i + 1 ) (need + (m - (Znth i sorted 0) ) ) ) ”
  &&  emp
).

Definition cost_entail_wit_2_split_goal_1 :=
forall (sorted: (@list Z)) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (MedianCostPrefix sorted m (i + 1 ) (need + (m - (Znth i sorted 0) ) ) )
.

Definition cost_entail_wit_3_1 :=
(
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (mono_nondec sorted )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : ((n ÷ 2 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH14 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (IntArray.full a n sorted )
) \/
(
forall (sorted: (@list Z)) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (mono_nondec sorted )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : ((n ÷ 2 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH14 : (MedianCostPrefix sorted m i need )),
  TT && emp 
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  emp
).

Definition cost_entail_wit_3_1_split_goal_1 :=
forall (sorted: (@list Z)) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (mono_nondec sorted )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : ((n ÷ 2 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH14 : (MedianCostPrefix sorted m i need )),
  (need = (MedianRaiseCost (sorted) (m)))
.

Definition cost_entail_wit_3_2 :=
(
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (IntArray.full a n sorted )
) \/
(
forall (sorted: (@list Z)) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  TT && emp 
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  emp
).

Definition cost_entail_wit_3_2_split_goal_1 :=
forall (sorted: (@list Z)) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) >= m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (need = (MedianRaiseCost (sorted) (m)))
.

Definition cost_return_wit_1 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (need: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 200000)) (PreH3 : (0 <= m)) (PreH4 : (m <= 2000000000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (mono_nondec sorted )) (PreH7 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH8 : (need = (MedianRaiseCost (sorted) (m)))),
  (IntArray.full a n sorted )
|--
  “ (need = (MedianRaiseCost (sorted) (m))) ”
  &&  (IntArray.full a n sorted )
.

Definition cost_partial_solve_wit_1 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 200000)) (PreH4 : (0 <= m)) (PreH5 : (m <= 2000000000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (mono_nondec sorted )) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (0 <= i)) (PreH10 : ((n ÷ 2 ) <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= need)) (PreH13 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH14 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ ((n ÷ 2 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= ((i - (n ÷ 2 ) ) * 2000000000 )) ”
  &&  “ (MedianCostPrefix sorted m i need ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
.

Definition cost_partial_solve_wit_2 :=
forall (sorted: (@list Z)) (a: Z) (n: Z) (m: Z) (i: Z) (need: Z)  (PreH1 : ((Znth i sorted 0) < m)) (PreH2 : (i < n)) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (0 <= m)) (PreH6 : (m <= 2000000000)) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : (mono_nondec sorted )) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (0 <= i)) (PreH11 : ((n ÷ 2 ) <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= need)) (PreH14 : (need <= ((i - (n ÷ 2 ) ) * 2000000000 ))) (PreH15 : (MedianCostPrefix sorted m i need )),
  (IntArray.full a n sorted )
|--
  “ ((Znth i sorted 0) < m) ”
  &&  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= m) ”
  &&  “ (m <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (0 <= i) ”
  &&  “ ((n ÷ 2 ) <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= need) ”
  &&  “ (need <= ((i - (n ÷ 2 ) ) * 2000000000 )) ”
  &&  “ (MedianCostPrefix sorted m i need ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
.

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  ((( &( "hi" ) )) # Int64  |->_)
  **  (IntArray.full a n sorted )
  **  ((( &( "lo" ) )) # Int64  |-> (Znth (n ÷ 2 ) sorted 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
|--
  “ (2000000000 <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= 2000000000) ”
.

Definition solver_safety_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  ((( &( "lo" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (IntArray.full a n sorted )
|--
  “ ((n <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_3 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  ((( &( "lo" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  (IntArray.full a n sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_4 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
).

Definition solver_safety_wit_4_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX) ”
.

Definition solver_safety_wit_4_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((INT64_MIN) <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition solver_safety_wit_5 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((((hi - lo ) + 1 ) <> (INT64_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition solver_safety_wit_6 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ (((hi - lo ) + 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((hi - lo ) + 1 )) ”
.

Definition solver_safety_wit_7 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((hi - lo ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (hi - lo )) ”
.

Definition solver_safety_wit_8 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_9 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition solver_safety_wit_10 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
  **  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
  **  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
).

Definition solver_safety_wit_10_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
  **  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= INT64_MAX) ”
.

Definition solver_safety_wit_10_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
  **  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ ((INT64_MIN) <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
  **  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (l1: (@list Z))  (PreH1 : (Permutation values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values )) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  (IntArray.full a n l1 )
|--
  EX (sorted: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  “ ((n ÷ 2 ) < n) ”
  &&  (IntArray.full a n sorted )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (l1: (@list Z))  (PreH1 : (Permutation values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values )) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  TT && emp 
|--
  “ ((n ÷ 2 ) < n) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= 1000000000))) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (l1: (@list Z))  (PreH1 : (Permutation values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values )) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  ((n ÷ 2 ) < n)
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (l1: (@list Z))  (PreH1 : (Permutation values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values )) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  (0 <= (n ÷ 2 ))
.

Definition solver_entail_wit_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (l1: (@list Z))  (PreH1 : (Permutation values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values )) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j l1 0)) /\ ((Znth j l1 0) <= 1000000000)))
.

Definition solver_entail_wit_1_split_goal_4 :=
forall (values: (@list Z)) (n: Z) (k: Z) (l1: (@list Z))  (PreH1 : (Permutation values l1 )) (PreH2 : (mono_nondec l1 )) (PreH3 : (1 <= k)) (PreH4 : (k <= 1000000000)) (PreH5 : (Pre k values )) (PreH6 : (1 <= n)) (PreH7 : (n <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH9 : (n = ((@Zlength Z) (values)))),
  (((@Zlength Z) (l1)) = n)
.

Definition solver_entail_wit_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_2 0)) /\ ((Znth j sorted_2 0) <= 1000000000))) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (mono_nondec sorted_2 ) ”
  &&  “ (1 <= (Znth (n ÷ 2 ) sorted 0)) ”
  &&  “ ((Znth (n ÷ 2 ) sorted 0) <= 2000000000) ”
  &&  “ (2000000000 <= 2000000000) ”
  &&  “ (MedianSearchBounds values k (Znth (n ÷ 2 ) sorted 0) 2000000000 ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  TT && emp 
|--
  “ (MedianSearchBounds values k (Znth (n ÷ 2 ) sorted 0) 2000000000 ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  (MedianSearchBounds values k (Znth (n ÷ 2 ) sorted 0) 2000000000 )
.

Definition solver_entail_wit_3_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_2 0)) /\ ((Znth j sorted_2 0) <= 1000000000))) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (mono_nondec sorted_2 ) ”
  &&  “ (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (hi <= 2000000000) ”
  &&  “ (MedianSearchBounds values k (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) hi ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  TT && emp 
|--
  “ (MedianSearchBounds values k (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) hi ) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi) ”
  &&  “ (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  emp
).

Definition solver_entail_wit_3_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (MedianSearchBounds values k (lo + (((hi - lo ) + 1 ) ÷ 2 ) ) hi )
.

Definition solver_entail_wit_3_1_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= hi)
.

Definition solver_entail_wit_3_1_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval <= k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (1 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
.

Definition solver_entail_wit_3_2 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted_2 0)) /\ ((Znth j sorted_2 0) <= 1000000000))) ”
  &&  “ (Permutation values sorted_2 ) ”
  &&  “ (mono_nondec sorted_2 ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000000) ”
  &&  “ (MedianSearchBounds values k lo ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  TT && emp 
|--
  “ (MedianSearchBounds values k lo ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) ) ”
  &&  “ (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000000) ”
  &&  “ (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 )) ”
  &&  emp
).

Definition solver_entail_wit_3_2_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (MedianSearchBounds values k lo ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) )
.

Definition solver_entail_wit_3_2_split_goal_2 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ) <= 2000000000)
.

Definition solver_entail_wit_3_2_split_goal_3 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z) (retval: Z)  (PreH1 : (retval > k)) (PreH2 : (retval = (MedianRaiseCost (sorted) ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ))))) (PreH3 : (lo < hi)) (PreH4 : (1 <= k)) (PreH5 : (k <= 1000000000)) (PreH6 : (Pre k values )) (PreH7 : (1 <= n)) (PreH8 : (n <= 200000)) (PreH9 : (n = ((@Zlength Z) (values)))) (PreH10 : (((@Zlength Z) (sorted)) = n)) (PreH11 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH12 : (Permutation values sorted )) (PreH13 : (mono_nondec sorted )) (PreH14 : (1 <= lo)) (PreH15 : (lo <= hi)) (PreH16 : (hi <= 2000000000)) (PreH17 : (MedianSearchBounds values k lo hi )),
  (lo <= ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) - 1 ))
.

Definition solver_return_wit_1 :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
|--
  EX (a_after: (@list Z)) ,
  “ (Spec k values lo ) ”
  &&  “ (Permutation values a_after ) ”
  &&  (IntArray.full a n a_after )
) \/
(
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  TT && emp 
|--
  “ (Spec k values lo ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo >= hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  (Spec k values lo )
.

Definition solver_partial_solve_wit_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z)  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000)))) (PreH7 : (n = ((@Zlength Z) (values)))),
  (IntArray.full a n values )
|--
  “ (0 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i values 0)) /\ ((Znth i values 0) <= 1000000000))) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  (IntArray.full a n values )
.

Definition solver_partial_solve_wit_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z))  (PreH1 : (1 <= k)) (PreH2 : (k <= 1000000000)) (PreH3 : (Pre k values )) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (n = ((@Zlength Z) (values)))) (PreH7 : (((@Zlength Z) (sorted)) = n)) (PreH8 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH9 : (Permutation values sorted )) (PreH10 : (mono_nondec sorted )) (PreH11 : (0 <= (n ÷ 2 ))) (PreH12 : ((n ÷ 2 ) < n)),
  (IntArray.full a n sorted )
|--
  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (0 <= (n ÷ 2 )) ”
  &&  “ ((n ÷ 2 ) < n) ”
  &&  (((a + ((n ÷ 2 ) * sizeof(INT)))) # Int  |-> (Znth (n ÷ 2 ) sorted 0))
  **  (IntArray.missing_i a (n ÷ 2 ) 0 n sorted )
.

Definition solver_partial_solve_wit_3_pure :=
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
) \/
(
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH5 : (hi >= INT64_MIN)) (PreH6 : (lo >= INT64_MIN)) (PreH7 : (k >= INT64_MIN)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values )) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Z) (values)))) (PreH18 : (((@Zlength Z) (sorted)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH20 : (Permutation values sorted )) (PreH21 : (mono_nondec sorted )) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000000) ”
).

Definition solver_partial_solve_wit_3_pure_split_goal_1 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH5 : (hi >= INT64_MIN)) (PreH6 : (lo >= INT64_MIN)) (PreH7 : (k >= INT64_MIN)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values )) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Z) (values)))) (PreH18 : (((@Zlength Z) (sorted)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH20 : (Permutation values sorted )) (PreH21 : (mono_nondec sorted )) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
.

Definition solver_partial_solve_wit_3_pure_split_goal_2 :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (hi <= INT64_MAX)) (PreH2 : (lo <= INT64_MAX)) (PreH3 : (k <= INT64_MAX)) (PreH4 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= INT64_MAX)) (PreH5 : (hi >= INT64_MIN)) (PreH6 : (lo >= INT64_MIN)) (PreH7 : (k >= INT64_MIN)) (PreH8 : ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) >= INT64_MIN)) (PreH9 : (n <= INT_MAX)) (PreH10 : (n >= INT_MIN)) (PreH11 : (lo < hi)) (PreH12 : (1 <= k)) (PreH13 : (k <= 1000000000)) (PreH14 : (Pre k values )) (PreH15 : (1 <= n)) (PreH16 : (n <= 200000)) (PreH17 : (n = ((@Zlength Z) (values)))) (PreH18 : (((@Zlength Z) (sorted)) = n)) (PreH19 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH20 : (Permutation values sorted )) (PreH21 : (mono_nondec sorted )) (PreH22 : (1 <= lo)) (PreH23 : (lo <= hi)) (PreH24 : (hi <= 2000000000)) (PreH25 : (MedianSearchBounds values k lo hi )),
  ((( &( "mid" ) )) # Int64  |-> (lo + (((hi - lo ) + 1 ) ÷ 2 ) ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int64  |-> k)
  **  ((( &( "lo" ) )) # Int64  |-> lo)
  **  ((( &( "hi" ) )) # Int64  |-> hi)
  **  (IntArray.full a n sorted )
|--
  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000000) ”
.

Definition solver_partial_solve_wit_3_aux :=
forall (values: (@list Z)) (a: Z) (n: Z) (k: Z) (sorted: (@list Z)) (lo: Z) (hi: Z)  (PreH1 : (lo < hi)) (PreH2 : (1 <= k)) (PreH3 : (k <= 1000000000)) (PreH4 : (Pre k values )) (PreH5 : (1 <= n)) (PreH6 : (n <= 200000)) (PreH7 : (n = ((@Zlength Z) (values)))) (PreH8 : (((@Zlength Z) (sorted)) = n)) (PreH9 : forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000)))) (PreH10 : (Permutation values sorted )) (PreH11 : (mono_nondec sorted )) (PreH12 : (1 <= lo)) (PreH13 : (lo <= hi)) (PreH14 : (hi <= 2000000000)) (PreH15 : (MedianSearchBounds values k lo hi )),
  (IntArray.full a n sorted )
|--
  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (0 <= (lo + (((hi - lo ) + 1 ) ÷ 2 ) )) ”
  &&  “ ((lo + (((hi - lo ) + 1 ) ÷ 2 ) ) <= 2000000000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < n)) -> ((1 <= (Znth i sorted 0)) /\ ((Znth i sorted 0) <= 1000000000))) ”
  &&  “ (lo < hi) ”
  &&  “ (1 <= k) ”
  &&  “ (k <= 1000000000) ”
  &&  “ (Pre k values ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (n = ((@Zlength Z) (values))) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ forall (j : Z), (((0 <= j) /\ (j < n)) -> ((1 <= (Znth j sorted 0)) /\ ((Znth j sorted 0) <= 1000000000))) ”
  &&  “ (Permutation values sorted ) ”
  &&  “ (mono_nondec sorted ) ”
  &&  “ (1 <= lo) ”
  &&  “ (lo <= hi) ”
  &&  “ (hi <= 2000000000) ”
  &&  “ (MedianSearchBounds values k lo hi ) ”
  &&  (IntArray.full a n sorted )
.

Definition solver_partial_solve_wit_3 := solver_partial_solve_wit_3_pure -> solver_partial_solve_wit_3_aux.

Module Type VC_Correct.


Axiom proof_of_cost_safety_wit_1 : cost_safety_wit_1.
Axiom proof_of_cost_safety_wit_2 : cost_safety_wit_2.
Axiom proof_of_cost_safety_wit_3 : cost_safety_wit_3.
Axiom proof_of_cost_safety_wit_4 : cost_safety_wit_4.
Axiom proof_of_cost_safety_wit_5 : cost_safety_wit_5.
Axiom proof_of_cost_safety_wit_6 : cost_safety_wit_6.
Axiom proof_of_cost_safety_wit_7 : cost_safety_wit_7.
Axiom proof_of_cost_entail_wit_1 : cost_entail_wit_1.
Axiom proof_of_cost_entail_wit_2 : cost_entail_wit_2.
Axiom proof_of_cost_entail_wit_3_1 : cost_entail_wit_3_1.
Axiom proof_of_cost_entail_wit_3_2 : cost_entail_wit_3_2.
Axiom proof_of_cost_return_wit_1 : cost_return_wit_1.
Axiom proof_of_cost_partial_solve_wit_1 : cost_partial_solve_wit_1.
Axiom proof_of_cost_partial_solve_wit_2 : cost_partial_solve_wit_2.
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
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3_pure : solver_partial_solve_wit_3_pure.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.

End VC_Correct.
