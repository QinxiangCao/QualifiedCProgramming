From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan Require Import money_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan Require Import money_c_program_spec.
Import money_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.caoshuyuan.money_lib.
Local Open Scope sac_scope.

(*----- Function swap -----*)

Definition swap_return_wit_1 :=
(
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  (IntArray.full arr n ((@replace_Znth Z) (j) ((Znth i l 0)) (((@replace_Znth Z) (i) ((Znth j l 0)) (l)))) )
|--
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))))) = n) ”
  &&  (IntArray.full arr n ((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))) )
) \/
(
forall (n: Z) (l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  TT && emp 
|--
  “ (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))))) = n) ”
  &&  emp
).

Definition swap_return_wit_1_split_goal_1 :=
forall (n: Z) (l: (@list Z)) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) (i) (l) (0))) (((@replace_Znth Z) (i) (((@Znth Z) (j) (l) (0))) (l)))))) = n)
.

Definition swap_partial_solve_wit_1 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  (IntArray.full arr n l )
|--
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l)) <= n) ”
  &&  “ (n <= ((@Zlength Z) (l))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |-> (Znth i l 0))
  **  (IntArray.missing_i arr i 0 n l )
.

Definition swap_partial_solve_wit_2 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  (IntArray.full arr n l )
|--
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l)) <= n) ”
  &&  “ (n <= ((@Zlength Z) (l))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l 0))
  **  (IntArray.missing_i arr j 0 n l )
.

Definition swap_partial_solve_wit_3 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  (IntArray.full arr n l )
|--
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l)) <= n) ”
  &&  “ (n <= ((@Zlength Z) (l))) ”
  &&  (((arr + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr i 0 n l )
.

Definition swap_partial_solve_wit_4 :=
forall (n: Z) (l: (@list Z)) (arr: Z) (i: Z) (j: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j < n)) (PreH7 : (((@Zlength Z) (l)) <= n)) (PreH8 : (n <= ((@Zlength Z) (l)))),
  (IntArray.full arr n ((@replace_Znth Z) (i) ((Znth j l 0)) (l)) )
|--
  “ (0 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (((@Zlength Z) (l)) <= n) ”
  &&  “ (n <= ((@Zlength Z) (l))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i arr j 0 n ((@replace_Znth Z) (i) ((Znth j l 0)) (l)) )
.

(*----- Function partition -----*)

Definition partition_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH11 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (low <= j)) (PreH15 : (j <= high)) (PreH16 : (Permutation l l1 )) (PreH17 : (same_outside_range l l1 low high )) (PreH18 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH19 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH11 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (low <= j)) (PreH15 : (j <= high)) (PreH16 : (Permutation l l1 )) (PreH17 : (same_outside_range l l1 low high )) (PreH18 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH19 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr ((@Zlength Z) (l)) ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr ((@Zlength Z) (l)) ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH11 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (low <= j)) (PreH15 : (j <= high)) (PreH16 : (Permutation l l1 )) (PreH17 : (same_outside_range l l1 low high )) (PreH18 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH19 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH11 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (low <= j)) (PreH15 : (j <= high)) (PreH16 : (Permutation l l1 )) (PreH17 : (same_outside_range l l1 low high )) (PreH18 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH19 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (l1)) = n)) (PreH9 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH10 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (low <= j)) (PreH14 : (j <= high)) (PreH15 : (Permutation l l1 )) (PreH16 : (same_outside_range l l1 low high )) (PreH17 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH18 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (l1)) = n)) (PreH9 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH10 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (low <= j)) (PreH14 : (j <= high)) (PreH15 : (Permutation l l1 )) (PreH16 : (same_outside_range l l1 low high )) (PreH17 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH18 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr ((@Zlength Z) (l)) ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr ((@Zlength Z) (l)) ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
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
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ ((Znth high l 0) = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (((@Znth Z) (high) (l1) (0)) = (Znth high l 0)) ”
  &&  “ ((low - 1 ) <= (low - 1 )) ”
  &&  “ ((low - 1 ) < low) ”
  &&  “ (low <= low) ”
  &&  “ (low <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= (low - 1 ))) -> (((@Znth Z) (k) (l1) (0)) <= (Znth high l 0))) ”
  &&  “ forall (k : Z), ((((low - 1 ) < k) /\ (k < low)) -> ((Znth high l 0) < ((@Znth Z) (k) (l1) (0)))) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ forall (k : Z), ((((low - 1 ) < k) /\ (k < low)) -> ((Znth high l 0) < ((@Znth Z) (k) (l) (0)))) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= (low - 1 ))) -> (((@Znth Z) (k) (l) (0)) <= (Znth high l 0))) ”
  &&  “ (same_outside_range l l low high ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition partition_entail_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  forall (k : Z), ((((low - 1 ) < k) /\ (k < low)) -> ((Znth high l 0) < ((@Znth Z) (k) (l) (0))))
.

Definition partition_entail_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  forall (k : Z), (((low <= k) /\ (k <= (low - 1 ))) -> (((@Znth Z) (k) (l) (0)) <= (Znth high l 0)))
.

Definition partition_entail_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  (same_outside_range l l low high )
.

Definition partition_entail_wit_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  (Permutation l l )
.

Definition partition_entail_wit_2_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr ((@Zlength Z) (l)) ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
|--
  EX (l1_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_2)) = n) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (((@Znth Z) (high) (l1_2) (0)) = pivot) ”
  &&  “ ((low - 1 ) <= (i + 1 )) ”
  &&  “ ((i + 1 ) < (j + 1 )) ”
  &&  “ (low <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= (i + 1 ))) -> (((@Znth Z) (k) (l1_2) (0)) <= pivot)) ”
  &&  “ forall (k : Z), ((((i + 1 ) < k) /\ (k < (j + 1 ))) -> (pivot < ((@Znth Z) (k) (l1_2) (0)))) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  TT && emp 
|--
  “ forall (k : Z), ((((i + 1 ) < k) /\ (k < (j + 1 ))) -> (((@Znth Z) (high) (l) (0)) < ((@Znth Z) (k) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1))))) (0)))) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= (i + 1 ))) -> (((@Znth Z) (k) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1))))) (0)) <= ((@Znth Z) (high) (l) (0)))) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) ) ”
  &&  “ (((@Znth Z) (high) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1))))) (0)) = pivot) ”
  &&  emp
).

Definition partition_entail_wit_2_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  forall (k : Z), ((((i + 1 ) < k) /\ (k < (j + 1 ))) -> (((@Znth Z) (high) (l) (0)) < ((@Znth Z) (k) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1))))) (0))))
.

Definition partition_entail_wit_2_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  forall (k : Z), (((low <= k) /\ (k <= (i + 1 ))) -> (((@Znth Z) (k) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1))))) (0)) <= ((@Znth Z) (high) (l) (0))))
.

Definition partition_entail_wit_2_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (same_outside_range l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) low high )
.

Definition partition_entail_wit_2_1_split_goal_4 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (Permutation l ((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))) )
.

Definition partition_entail_wit_2_1_split_goal_5 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : ((Znth j l1 0) <= pivot)) (PreH4 : (j < high)) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (0 <= low)) (PreH8 : (low <= high)) (PreH9 : (high < n)) (PreH10 : (((@Zlength Z) (l)) = n)) (PreH11 : (((@Zlength Z) (l1)) = n)) (PreH12 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH13 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH14 : ((low - 1 ) <= i)) (PreH15 : (i < j)) (PreH16 : (low <= j)) (PreH17 : (j <= high)) (PreH18 : (Permutation l l1 )) (PreH19 : (same_outside_range l l1 low high )) (PreH20 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH21 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (((@Znth Z) (high) (((@replace_Znth Z) (j) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (j) (l1) (0))) (l1))))) (0)) = pivot)
.

Definition partition_entail_wit_2_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) > pivot)) (PreH2 : (j < high)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH11 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (low <= j)) (PreH15 : (j <= high)) (PreH16 : (Permutation l l1 )) (PreH17 : (same_outside_range l l1 low high )) (PreH18 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH19 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_2)) = n) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (((@Znth Z) (high) (l1_2) (0)) = pivot) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < (j + 1 )) ”
  &&  “ (low <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1_2) (0)) <= pivot)) ”
  &&  “ forall (k : Z), (((i < k) /\ (k < (j + 1 ))) -> (pivot < ((@Znth Z) (k) (l1_2) (0)))) ”
  &&  (IntArray.full arr n l1_2 )
.

Definition partition_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr ((@Zlength Z) (l)) ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))) )
|--
  EX (l1_2: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_2)) = n) ”
  &&  “ (low <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= high) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (same_outside_range l l1_2 low high ) ”
  &&  “ (partitioned_at l1_2 low high (i + 1 ) ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  TT && emp 
|--
  “ (partitioned_at ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high (i + 1 ) ) ”
  &&  “ (same_outside_range l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high ) ”
  &&  “ (Permutation l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) ) ”
  &&  emp
).

Definition partition_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (partitioned_at ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high (i + 1 ) )
.

Definition partition_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (same_outside_range l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) low high )
.

Definition partition_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (((@Zlength Z) (l1)) = ((@Zlength Z) (l)))) (PreH2 : (((@Zlength Z) (((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (((@Znth Z) (high) (l1) (0))) (l1)))))) = ((@Zlength Z) (l)))) (PreH3 : (j >= high)) (PreH4 : (1 <= n)) (PreH5 : (n <= 100)) (PreH6 : (0 <= low)) (PreH7 : (low <= high)) (PreH8 : (high < n)) (PreH9 : (((@Zlength Z) (l)) = n)) (PreH10 : (((@Zlength Z) (l1)) = n)) (PreH11 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH12 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH13 : ((low - 1 ) <= i)) (PreH14 : (i < j)) (PreH15 : (low <= j)) (PreH16 : (j <= high)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 low high )) (PreH19 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH20 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (Permutation l ((@replace_Znth Z) (high) (((@Znth Z) ((i + 1 )) (l1) (0))) (((@replace_Znth Z) ((i + 1 )) (pivot) (l1)))) )
.

Definition partition_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= low)) (PreH4 : (low <= high)) (PreH5 : (high < n)) (PreH6 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (((arr + (high * sizeof(INT)))) # Int  |-> (Znth high l 0))
  **  (IntArray.missing_i arr high 0 n l )
.

Definition partition_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j < high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (l1)) = n)) (PreH9 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH10 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (low <= j)) (PreH14 : (j <= high)) (PreH15 : (Permutation l l1 )) (PreH16 : (same_outside_range l l1 low high )) (PreH17 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH18 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr n l1 )
|--
  “ (j < high) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (((@Znth Z) (high) (l1) (0)) = pivot) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (low <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot)) ”
  &&  “ forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0)))) ”
  &&  (((arr + (j * sizeof(INT)))) # Int  |-> (Znth j l1 0))
  **  (IntArray.missing_i arr j 0 n l1 )
.

Definition partition_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : ((Znth j l1 0) <= pivot)) (PreH2 : (j < high)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= low)) (PreH6 : (low <= high)) (PreH7 : (high < n)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH11 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH12 : ((low - 1 ) <= i)) (PreH13 : (i < j)) (PreH14 : (low <= j)) (PreH15 : (j <= high)) (PreH16 : (Permutation l l1 )) (PreH17 : (same_outside_range l l1 low high )) (PreH18 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH19 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr n l1 )
|--
  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (l))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l1)) <= ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= ((@Zlength Z) (l1))) ”
  &&  “ ((Znth j l1 0) <= pivot) ”
  &&  “ (j < high) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (((@Znth Z) (high) (l1) (0)) = pivot) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (low <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot)) ”
  &&  “ forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0)))) ”
  &&  (IntArray.full arr ((@Zlength Z) (l)) l1 )
.

Definition partition_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (low: Z) (high: Z) (l1: (@list Z)) (pivot: Z) (i: Z) (j: Z)  (PreH1 : (j >= high)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= low)) (PreH5 : (low <= high)) (PreH6 : (high < n)) (PreH7 : (((@Zlength Z) (l)) = n)) (PreH8 : (((@Zlength Z) (l1)) = n)) (PreH9 : (pivot = ((@Znth Z) (high) (l) (0)))) (PreH10 : (((@Znth Z) (high) (l1) (0)) = pivot)) (PreH11 : ((low - 1 ) <= i)) (PreH12 : (i < j)) (PreH13 : (low <= j)) (PreH14 : (j <= high)) (PreH15 : (Permutation l l1 )) (PreH16 : (same_outside_range l l1 low high )) (PreH17 : forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot))) (PreH18 : forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0))))),
  (IntArray.full arr n l1 )
|--
  “ (0 <= ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) < ((@Zlength Z) (l))) ”
  &&  “ (0 <= high) ”
  &&  “ (high < ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l1)) <= ((@Zlength Z) (l))) ”
  &&  “ (((@Zlength Z) (l)) <= ((@Zlength Z) (l1))) ”
  &&  “ (j >= high) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= low) ”
  &&  “ (low <= high) ”
  &&  “ (high < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (pivot = ((@Znth Z) (high) (l) (0))) ”
  &&  “ (((@Znth Z) (high) (l1) (0)) = pivot) ”
  &&  “ ((low - 1 ) <= i) ”
  &&  “ (i < j) ”
  &&  “ (low <= j) ”
  &&  “ (j <= high) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 low high ) ”
  &&  “ forall (k : Z), (((low <= k) /\ (k <= i)) -> (((@Znth Z) (k) (l1) (0)) <= pivot)) ”
  &&  “ forall (k : Z), (((i < k) /\ (k < j)) -> (pivot < ((@Znth Z) (k) (l1) (0)))) ”
  &&  (IntArray.full arr ((@Zlength Z) (l)) l1 )
.

(*----- Function quicksort_range -----*)

Definition quicksort_range_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1 )) (PreH7 : (same_outside_range l l1 left right )) (PreH8 : (partitioned_at l1 left right retval )) (PreH9 : (left < right)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= left)) (PreH13 : (left <= n)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1 )) (PreH7 : (same_outside_range l l1 left right )) (PreH8 : (partitioned_at l1 left right retval )) (PreH9 : (left < right)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= left)) (PreH13 : (left <= n)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (retval <= left)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (l1)) = n)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1 )) (PreH8 : (same_outside_range l l1 left right )) (PreH9 : (partitioned_at l1 left right retval )) (PreH10 : (left < right)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (0 <= left)) (PreH14 : (left <= n)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (l1)) = n)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1 )) (PreH8 : (same_outside_range l l1 left right )) (PreH9 : (partitioned_at l1 left right retval )) (PreH10 : (left < right)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (0 <= left)) (PreH14 : (left <= n)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (l1)) = n)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1 )) (PreH8 : (same_outside_range l l1 left right )) (PreH9 : (partitioned_at l1 left right retval )) (PreH10 : (left < right)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (0 <= left)) (PreH14 : (left <= n)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Z) (l)) = n)),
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
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (((@Zlength Z) (l1_3)) = n)) (PreH3 : (Permutation l1_2 l1_3 )) (PreH4 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Z) (l1)) = n)) (PreH8 : (((@Zlength Z) (l1_2)) = n)) (PreH9 : (Permutation l1 l1_2 )) (PreH10 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH11 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (((@Zlength Z) (l1)) = n)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 left right )) (PreH19 : (partitioned_at l1 left right retval )) (PreH20 : (left < right)) (PreH21 : (1 <= n)) (PreH22 : (n <= 100)) (PreH23 : (0 <= left)) (PreH24 : (left <= n)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1_3 )
|--
  EX (l1_4: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_4)) = n) ”
  &&  “ (Permutation l l1_4 ) ”
  &&  “ (same_outside_range l l1_4 left right ) ”
  &&  “ (range_nondecreasing l1_4 left right ) ”
  &&  (IntArray.full arr n l1_4 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (((@Zlength Z) (l1_3)) = n)) (PreH3 : (Permutation l1_2 l1_3 )) (PreH4 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Z) (l1)) = n)) (PreH8 : (((@Zlength Z) (l1_2)) = n)) (PreH9 : (Permutation l1 l1_2 )) (PreH10 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH11 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (((@Zlength Z) (l1)) = n)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 left right )) (PreH19 : (partitioned_at l1 left right retval )) (PreH20 : (left < right)) (PreH21 : (1 <= n)) (PreH22 : (n <= 100)) (PreH23 : (0 <= left)) (PreH24 : (left <= n)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_3 left right ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (Permutation l l1_3 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (((@Zlength Z) (l1_3)) = n)) (PreH3 : (Permutation l1_2 l1_3 )) (PreH4 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Z) (l1)) = n)) (PreH8 : (((@Zlength Z) (l1_2)) = n)) (PreH9 : (Permutation l1 l1_2 )) (PreH10 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH11 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (((@Zlength Z) (l1)) = n)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 left right )) (PreH19 : (partitioned_at l1 left right retval )) (PreH20 : (left < right)) (PreH21 : (1 <= n)) (PreH22 : (n <= 100)) (PreH23 : (0 <= left)) (PreH24 : (left <= n)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (((@Zlength Z) (l)) = n)),
  (range_nondecreasing l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (((@Zlength Z) (l1_3)) = n)) (PreH3 : (Permutation l1_2 l1_3 )) (PreH4 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Z) (l1)) = n)) (PreH8 : (((@Zlength Z) (l1_2)) = n)) (PreH9 : (Permutation l1 l1_2 )) (PreH10 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH11 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (((@Zlength Z) (l1)) = n)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 left right )) (PreH19 : (partitioned_at l1 left right retval )) (PreH20 : (left < right)) (PreH21 : (1 <= n)) (PreH22 : (n <= 100)) (PreH23 : (0 <= left)) (PreH24 : (left <= n)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (((@Zlength Z) (l)) = n)),
  (same_outside_range l l1_3 left right )
.

Definition quicksort_range_return_wit_1_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z)) (l1_3: (@list Z))  (PreH1 : (((@Zlength Z) (l1_2)) = n)) (PreH2 : (((@Zlength Z) (l1_3)) = n)) (PreH3 : (Permutation l1_2 l1_3 )) (PreH4 : (same_outside_range l1_2 l1_3 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_3 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (((@Zlength Z) (l1)) = n)) (PreH8 : (((@Zlength Z) (l1_2)) = n)) (PreH9 : (Permutation l1 l1_2 )) (PreH10 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH11 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH12 : (retval > left)) (PreH13 : (((@Zlength Z) (l)) = n)) (PreH14 : (((@Zlength Z) (l1)) = n)) (PreH15 : (left <= retval)) (PreH16 : (retval <= right)) (PreH17 : (Permutation l l1 )) (PreH18 : (same_outside_range l l1 left right )) (PreH19 : (partitioned_at l1 left right retval )) (PreH20 : (left < right)) (PreH21 : (1 <= n)) (PreH22 : (n <= 100)) (PreH23 : (0 <= left)) (PreH24 : (left <= n)) (PreH25 : ((-1) <= right)) (PreH26 : (right < n)) (PreH27 : (((@Zlength Z) (l)) = n)),
  (Permutation l l1_3 )
.

Definition quicksort_range_return_wit_2 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (((@Zlength Z) (l1_2)) = n)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_3)) = n) ”
  &&  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (((@Zlength Z) (l1_2)) = n)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_2_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (((@Zlength Z) (l1_2)) = n)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (((@Zlength Z) (l1_2)) = n)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_2_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (((@Zlength Z) (l1)) = n)) (PreH2 : (((@Zlength Z) (l1_2)) = n)) (PreH3 : (Permutation l1 l1_2 )) (PreH4 : (same_outside_range l1 l1_2 (retval + 1 ) right )) (PreH5 : (range_nondecreasing l1_2 (retval + 1 ) right )) (PreH6 : (retval < right)) (PreH7 : (retval <= left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_3 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1_2 )
|--
  EX (l1_3: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_3)) = n) ”
  &&  “ (Permutation l l1_3 ) ”
  &&  “ (same_outside_range l l1_3 left right ) ”
  &&  “ (range_nondecreasing l1_3 left right ) ”
  &&  (IntArray.full arr n l1_3 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (range_nondecreasing l1_2 left right ) ”
  &&  “ (same_outside_range l l1_2 left right ) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  emp
).

Definition quicksort_range_return_wit_3_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (range_nondecreasing l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (same_outside_range l l1_2 left right )
.

Definition quicksort_range_return_wit_3_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval >= right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (Permutation l l1_2 )
.

Definition quicksort_range_return_wit_4 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= left)) (PreH5 : (left <= n)) (PreH6 : ((-1) <= right)) (PreH7 : (right < n)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  EX (l1: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (range_nondecreasing l1 left right ) ”
  &&  (IntArray.full arr n l1 )
) \/
(
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= left)) (PreH5 : (left <= n)) (PreH6 : ((-1) <= right)) (PreH7 : (right < n)) (PreH8 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (range_nondecreasing l left right ) ”
  &&  “ (same_outside_range l l left right ) ”
  &&  “ (Permutation l l ) ”
  &&  emp
).

Definition quicksort_range_return_wit_4_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= left)) (PreH5 : (left <= n)) (PreH6 : ((-1) <= right)) (PreH7 : (right < n)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (range_nondecreasing l left right )
.

Definition quicksort_range_return_wit_4_split_goal_2 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= left)) (PreH5 : (left <= n)) (PreH6 : ((-1) <= right)) (PreH7 : (right < n)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (same_outside_range l l left right )
.

Definition quicksort_range_return_wit_4_split_goal_3 :=
forall (l: (@list Z)) (n: Z) (left: Z) (right: Z)  (PreH1 : (left >= right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= left)) (PreH5 : (left <= n)) (PreH6 : ((-1) <= right)) (PreH7 : (right < n)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (Permutation l l )
.

Definition quicksort_range_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z)  (PreH1 : (left < right)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= left)) (PreH5 : (left <= n)) (PreH6 : ((-1) <= right)) (PreH7 : (right < n)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (left < right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )
.

Definition quicksort_range_partial_solve_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval > left)) (PreH2 : (((@Zlength Z) (l)) = n)) (PreH3 : (((@Zlength Z) (l1)) = n)) (PreH4 : (left <= retval)) (PreH5 : (retval <= right)) (PreH6 : (Permutation l l1 )) (PreH7 : (same_outside_range l l1 left right )) (PreH8 : (partitioned_at l1 left right retval )) (PreH9 : (left < right)) (PreH10 : (1 <= n)) (PreH11 : (n <= 100)) (PreH12 : (0 <= left)) (PreH13 : (left <= n)) (PreH14 : ((-1) <= right)) (PreH15 : (right < n)) (PreH16 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= (retval - 1 )) ”
  &&  “ ((retval - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (retval > left) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l1 )
.

Definition quicksort_range_partial_solve_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z)) (l1_2: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (((@Zlength Z) (l1_2)) = n)) (PreH4 : (Permutation l1 l1_2 )) (PreH5 : (same_outside_range l1 l1_2 left (retval - 1 ) )) (PreH6 : (range_nondecreasing l1_2 left (retval - 1 ) )) (PreH7 : (retval > left)) (PreH8 : (((@Zlength Z) (l)) = n)) (PreH9 : (((@Zlength Z) (l1)) = n)) (PreH10 : (left <= retval)) (PreH11 : (retval <= right)) (PreH12 : (Permutation l l1 )) (PreH13 : (same_outside_range l l1 left right )) (PreH14 : (partitioned_at l1 left right retval )) (PreH15 : (left < right)) (PreH16 : (1 <= n)) (PreH17 : (n <= 100)) (PreH18 : (0 <= left)) (PreH19 : (left <= n)) (PreH20 : ((-1) <= right)) (PreH21 : (right < n)) (PreH22 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1_2 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((retval + 1 ) <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l1_2)) = n) ”
  &&  “ (retval < right) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (((@Zlength Z) (l1_2)) = n) ”
  &&  “ (Permutation l1 l1_2 ) ”
  &&  “ (same_outside_range l1 l1_2 left (retval - 1 ) ) ”
  &&  “ (range_nondecreasing l1_2 left (retval - 1 ) ) ”
  &&  “ (retval > left) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l1_2 )
.

Definition quicksort_range_partial_solve_wit_4 :=
forall (l: (@list Z)) (arr: Z) (n: Z) (left: Z) (right: Z) (retval: Z) (l1: (@list Z))  (PreH1 : (retval < right)) (PreH2 : (retval <= left)) (PreH3 : (((@Zlength Z) (l)) = n)) (PreH4 : (((@Zlength Z) (l1)) = n)) (PreH5 : (left <= retval)) (PreH6 : (retval <= right)) (PreH7 : (Permutation l l1 )) (PreH8 : (same_outside_range l l1 left right )) (PreH9 : (partitioned_at l1 left right retval )) (PreH10 : (left < right)) (PreH11 : (1 <= n)) (PreH12 : (n <= 100)) (PreH13 : (0 <= left)) (PreH14 : (left <= n)) (PreH15 : ((-1) <= right)) (PreH16 : (right < n)) (PreH17 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (retval + 1 )) ”
  &&  “ ((retval + 1 ) <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (retval < right) ”
  &&  “ (retval <= left) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (left <= retval) ”
  &&  “ (retval <= right) ”
  &&  “ (Permutation l l1 ) ”
  &&  “ (same_outside_range l l1 left right ) ”
  &&  “ (partitioned_at l1 left right retval ) ”
  &&  “ (left < right) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= left) ”
  &&  “ (left <= n) ”
  &&  “ ((-1) <= right) ”
  &&  “ (right < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l1 )
.

(*----- Function quicksort -----*)

Definition quicksort_safety_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition quicksort_safety_wit_2 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition quicksort_safety_wit_3 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (l)) = n)),
  ((( &( "arr" ) )) # Ptr  |-> arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full arr n l )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition quicksort_return_wit_1 :=
(
forall (l: (@list Z)) (arr: Z) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation l l1 )) (PreH4 : (same_outside_range l l1 0 (n - 1 ) )) (PreH5 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l1 )
|--
  EX (l1_2: (@list Z)) ,
  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (((@Zlength Z) (l1_2)) = n) ”
  &&  “ (Permutation l l1_2 ) ”
  &&  “ (increasing l1_2 ) ”
  &&  (IntArray.full arr n l1_2 )
) \/
(
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation l l1 )) (PreH4 : (same_outside_range l l1 0 (n - 1 ) )) (PreH5 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (l)) = n)),
  TT && emp 
|--
  “ (increasing l1 ) ”
  &&  emp
).

Definition quicksort_return_wit_1_split_goal_1 :=
forall (l: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (l)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation l l1 )) (PreH4 : (same_outside_range l l1 0 (n - 1 ) )) (PreH5 : (range_nondecreasing l1 0 (n - 1 ) )) (PreH6 : (1 <= n)) (PreH7 : (n <= 100)) (PreH8 : (((@Zlength Z) (l)) = n)),
  (increasing l1 )
.

Definition quicksort_partial_solve_wit_1 :=
forall (l: (@list Z)) (arr: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (l)) = n)),
  (IntArray.full arr n l )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ ((-1) <= (n - 1 )) ”
  &&  “ ((n - 1 ) < n) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (l)) = n) ”
  &&  (IntArray.full arr n l )
.

(*----- Function essential_coins -----*)

Definition essential_coins_safety_wit_1 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  ((( &( "answer" ) )) # Int  |->_)
  **  (IntArray.full coins n l1 )
  **  ((( &( "limit" ) )) # Int  |-> (Znth (n - 1 ) l1 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition essential_coins_safety_wit_2 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  ((( &( "limit" ) )) # Int  |->_)
  **  (IntArray.full coins n l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition essential_coins_safety_wit_3 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  ((( &( "limit" ) )) # Int  |->_)
  **  (IntArray.full coins n l1 )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_4 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  ((( &( "clear" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.full coins n l1 )
  **  ((( &( "limit" ) )) # Int  |-> (Znth (n - 1 ) l1 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition essential_coins_safety_wit_5 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "clear" ) )) # Int  |-> clear)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 clear zeroes )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition essential_coins_safety_wit_6 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (UCharArray.seg ( &( "reachable" ) ) 0 (clear + 1 ) ((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (clear + 1 ) 25001 )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "clear" ) )) # Int  |-> clear)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
|--
  “ ((clear + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (clear + 1 )) ”
.

Definition essential_coins_safety_wit_7 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (UCharArray.seg ( &( "reachable" ) ) 0 (clear + 1 ) ((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (clear + 1 ) 25001 )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "clear" ) )) # Int  |-> clear)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_8 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 clear zeroes )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition essential_coins_safety_wit_9 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 clear zeroes )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_10 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  ((( &( "i" ) )) # Int  |->_)
  **  (UCharArray.full ( &( "reachable" ) ) clear ((@replace_Znth Z) (0) (1) (zeroes)) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition essential_coins_safety_wit_11 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) = 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition essential_coins_safety_wit_12 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) = 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_13 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ ((value - coin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value - coin )) ”
.

Definition essential_coins_safety_wit_14 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) <> 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_15 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition essential_coins_safety_wit_16 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_17 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) <> 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition essential_coins_safety_wit_18 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) <> 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_19 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) <> 0)),
  (UCharArray.full ( &( "reachable" ) ) (limit + 1 ) ((@replace_Znth Z) (value) (1) (table)) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ ((value + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value + 1 )) ”
.

Definition essential_coins_safety_wit_20 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) <> 0)),
  (UCharArray.full ( &( "reachable" ) ) (limit + 1 ) ((@replace_Znth Z) (value) (1) (table)) )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_safety_wit_21 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) = 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ ((value + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (value + 1 )) ”
.

Definition essential_coins_safety_wit_22 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) = 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  ((( &( "coins" ) )) # Ptr  |-> coins)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "value" ) )) # Int  |-> value)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition essential_coins_entail_wit_1 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  (IntArray.full coins n l1 )
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  EX (sorted: (@list Z))  (zeroes: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (zeroes)) = 0) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ ((Znth (n - 1 ) l1 0) = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= (Znth (n - 1 ) l1 0)) ”
  &&  “ ((Znth (n - 1 ) l1 0) <= 25000) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((Znth (n - 1 ) l1 0) + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) (zeroes) (0)) = 0)) ”
  &&  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 0 zeroes )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) 0 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = 0)) ”
  &&  “ (0 <= ((Znth (n - 1 ) l1 0) + 1 )) ”
  &&  “ ((Znth (n - 1 ) l1 0) <= 25000) ”
  &&  “ (1 <= (Znth (n - 1 ) l1 0)) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (l1) (0))) /\ (((@Znth Z) (k) (l1) (0)) <= 25000))) ”
  &&  “ (((@Zlength Z) ((@nil Z))) = 0) ”
  &&  emp
).

Definition essential_coins_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  forall (k : Z), (((0 <= k) /\ (k < 0)) -> (((@Znth Z) (k) ((@nil Z)) (0)) = 0))
.

Definition essential_coins_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  (0 <= ((Znth (n - 1 ) l1 0) + 1 ))
.

Definition essential_coins_entail_wit_1_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  ((Znth (n - 1 ) l1 0) <= 25000)
.

Definition essential_coins_entail_wit_1_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  (1 <= (Znth (n - 1 ) l1 0))
.

Definition essential_coins_entail_wit_1_split_goal_5 :=
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (l1) (0))) /\ (((@Znth Z) (k) (l1) (0)) <= 25000)))
.

Definition essential_coins_entail_wit_1_split_goal_6 :=
forall (input: (@list Z)) (n: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  (((@Zlength Z) ((@nil Z))) = 0)
.

Definition essential_coins_entail_wit_2 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (UCharArray.seg ( &( "reachable" ) ) 0 (clear + 1 ) ((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))) )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (clear + 1 ) 25001 )
  **  (IntArray.full coins n sorted )
|--
  EX (sorted_2: (@list Z))  (zeroes_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (zeroes_2)) = (clear + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (answer = 0) ”
  &&  “ (0 <= (clear + 1 )) ”
  &&  “ ((clear + 1 ) <= (limit + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < (clear + 1 ))) -> (((@Znth Z) (k) (zeroes_2) (0)) = 0)) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (clear + 1 ) zeroes_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (clear + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  TT && emp 
|--
  “ forall (k : Z), (((0 <= k) /\ (k < (clear + 1 ))) -> (((@Znth Z) (k) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0)) ”
  &&  “ (((@Zlength Z) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))))) = (clear + 1 )) ”
  &&  emp
).

Definition essential_coins_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  forall (k : Z), (((0 <= k) /\ (k < (clear + 1 ))) -> (((@Znth Z) (k) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z)))))) (0)) = 0))
.

Definition essential_coins_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (((@Zlength Z) (((@app Z) (zeroes) (((@cons Z) (0) ((@nil Z))))))) = (clear + 1 ))
.

Definition essential_coins_entail_wit_3 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (UCharArray.full ( &( "reachable" ) ) clear ((@replace_Znth Z) (0) (1) (zeroes)) )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  EX (sorted_2: (@list Z))  (table: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 0) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) (0) (sorted_2)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (0) (sorted_2)) ((@sublist Z) (0) (0) (sorted_2)) table 0 limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (UCharArray.full ( &( "reachable" ) ) clear ((@replace_Znth Z) (0) (1) (zeroes)) )
|--
  EX (table: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 0) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) (0) (sorted)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (0) (sorted)) ((@sublist Z) (0) (0) (sorted)) table 0 limit ) ”
  &&  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
).

Definition essential_coins_entail_wit_4 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i sorted 0) = ((@Znth Z) (i) (sorted_2) (0))) ”
  &&  “ (1 <= (Znth i sorted 0)) ”
  &&  “ ((Znth i sorted 0) <= limit) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) (i) (sorted_2)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted_2)) ((@sublist Z) (0) (i) (sorted_2)) table_2 0 limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  TT && emp 
|--
  “ ((Znth i sorted 0) <= limit) ”
  &&  “ (1 <= (Znth i sorted 0)) ”
  &&  emp
).

Definition essential_coins_entail_wit_4_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  ((Znth i sorted 0) <= limit)
.

Definition essential_coins_entail_wit_4_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  (1 <= (Znth i sorted 0))
.

Definition essential_coins_entail_wit_5 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) = 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted_2) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= coin) ”
  &&  “ (coin <= (limit + 1 )) ”
  &&  “ (1 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted_2)) (answer + 1 ) ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted_2)) ((@sublist Z) (0) ((i + 1 )) (sorted_2)) table_2 coin limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) = 0)),
  TT && emp 
|--
  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table coin limit ) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) (answer + 1 ) ) ”
  &&  emp
).

Definition essential_coins_entail_wit_5_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) = 0)),
  (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table coin limit )
.

Definition essential_coins_entail_wit_5_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) = 0)),
  (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) (answer + 1 ) )
.

Definition essential_coins_entail_wit_6_1 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted_2)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) ((i + 1 )) (sorted_2)) ((@sublist Z) (0) ((i + 1 )) (sorted_2)) table_2 0 limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  TT && emp 
|--
  “ (MoneyTable ((@sublist Z) (0) ((i + 1 )) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table 0 limit ) ”
  &&  emp
).

Definition essential_coins_entail_wit_6_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  (MoneyTable ((@sublist Z) (0) ((i + 1 )) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table 0 limit )
.

Definition essential_coins_entail_wit_6_2 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) <> 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted_2)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) ((i + 1 )) (sorted_2)) ((@sublist Z) (0) ((i + 1 )) (sorted_2)) table_2 0 limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) <> 0)),
  TT && emp 
|--
  “ (MoneyTable ((@sublist Z) (0) ((i + 1 )) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table 0 limit ) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer ) ”
  &&  emp
).

Definition essential_coins_entail_wit_6_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) <> 0)),
  (MoneyTable ((@sublist Z) (0) ((i + 1 )) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table 0 limit )
.

Definition essential_coins_entail_wit_6_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )) (PreH21 : ((Znth (coin - 0 ) table 0) <> 0)),
  (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )
.

Definition essential_coins_entail_wit_7_1 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) <> 0)),
  (UCharArray.full ( &( "reachable" ) ) (limit + 1 ) ((@replace_Znth Z) (value) (1) (table)) )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted_2) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= (value + 1 )) ”
  &&  “ ((value + 1 ) <= (limit + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted_2)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted_2)) ((@sublist Z) (0) ((i + 1 )) (sorted_2)) table_2 (value + 1 ) limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) <> 0)),
  (UCharArray.full ( &( "reachable" ) ) (limit + 1 ) ((@replace_Znth Z) (value) (1) (table)) )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= (value + 1 )) ”
  &&  “ ((value + 1 ) <= (limit + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table_2 (value + 1 ) limit ) ”
  &&  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
).

Definition essential_coins_entail_wit_7_2 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) = 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted_2) (0))) /\ (((@Znth Z) (k) (sorted_2) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted_2) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted_2) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= (value + 1 )) ”
  &&  “ ((value + 1 ) <= (limit + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted_2)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted_2)) ((@sublist Z) (0) ((i + 1 )) (sorted_2)) table_2 (value + 1 ) limit ) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) = 0)),
  TT && emp 
|--
  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table (value + 1 ) limit ) ”
  &&  emp
).

Definition essential_coins_entail_wit_7_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) = 0)),
  (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table (value + 1 ) limit )
.

Definition essential_coins_return_wit_1 :=
(
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  EX (sorted_2: (@list Z))  (table_2: (@list Z))  (limit_2: Z) ,
  “ (MinimumMoney input answer ) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (((@Zlength Z) (table_2)) = (limit_2 + 1 )) ”
  &&  “ (1 <= limit_2) ”
  &&  “ (limit_2 <= 25000) ”
  &&  (IntArray.full coins n sorted_2 )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit_2 + 1 ) table_2 )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit_2 + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  TT && emp 
|--
  “ (MinimumMoney input answer ) ”
  &&  emp
).

Definition essential_coins_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  (MinimumMoney input answer )
.

Definition essential_coins_partial_solve_wit_1 :=
forall (input: (@list Z)) (n: Z) (coins: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : ((@NoDup Z) input )) (PreH5 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  (IntArray.full coins n input )
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ ((@NoDup Z) input ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000))) ”
  &&  (IntArray.full coins n input )
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
.

Definition essential_coins_partial_solve_wit_2 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (l1: (@list Z))  (PreH1 : (((@Zlength Z) (input)) = n)) (PreH2 : (((@Zlength Z) (l1)) = n)) (PreH3 : (Permutation input l1 )) (PreH4 : (increasing l1 )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : (((@Zlength Z) (input)) = n)) (PreH8 : ((@NoDup Z) input )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000)))),
  (IntArray.full coins n l1 )
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
|--
  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (l1)) = n) ”
  &&  “ (Permutation input l1 ) ”
  &&  “ (increasing l1 ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ ((@NoDup Z) input ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (input) (0))) /\ (((@Znth Z) (k) (input) (0)) <= 25000))) ”
  &&  (((coins + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) l1 0))
  **  (IntArray.missing_i coins (n - 1 ) 0 n l1 )
  **  (UCharArray.undef_full ( &( "reachable" ) ) 25001 )
.

Definition essential_coins_partial_solve_wit_3 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 clear zeroes )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  “ (clear <= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (zeroes)) = clear) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (answer = 0) ”
  &&  “ (0 <= clear) ”
  &&  “ (clear <= (limit + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0)) ”
  &&  (((( &( "reachable" ) ) + (clear * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (clear + 1 ) 25001 )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 clear zeroes )
.

Definition essential_coins_partial_solve_wit_4 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (zeroes: (@list Z)) (clear: Z) (limit: Z) (answer: Z)  (PreH1 : (clear > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (zeroes)) = clear)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (answer = 0)) (PreH14 : (0 <= clear)) (PreH15 : (clear <= (limit + 1 ))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0))),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 clear zeroes )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
|--
  “ (clear > limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (zeroes)) = clear) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (answer = 0) ”
  &&  “ (0 <= clear) ”
  &&  “ (clear <= (limit + 1 )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < clear)) -> (((@Znth Z) (k) (zeroes) (0)) = 0)) ”
  &&  (((( &( "reachable" ) ) + (0 * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ( &( "reachable" ) ) 0 0 clear zeroes )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) clear 25001 )
.

Definition essential_coins_partial_solve_wit_5 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i <= n)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH18 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit ) ”
  &&  (((coins + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i coins i 0 n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
.

Definition essential_coins_partial_solve_wit_6 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH9 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH10 : (1 <= limit)) (PreH11 : (limit <= 25000)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= i)) (PreH19 : (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer )) (PreH20 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit )),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) (i) (sorted)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) (i) (sorted)) table 0 limit ) ”
  &&  (((( &( "reachable" ) ) + (coin * sizeof(UCHAR)))) # UChar  |-> (Znth (coin - 0 ) table 0))
  **  (UCharArray.missing_i ( &( "reachable" ) ) coin 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
.

Definition essential_coins_partial_solve_wit_7 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )),
  (IntArray.full coins n sorted )
  **  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (value <= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= value) ”
  &&  “ (value <= (limit + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit ) ”
  &&  (((( &( "reachable" ) ) + ((value - coin ) * sizeof(UCHAR)))) # UChar  |-> (Znth ((value - coin ) - 0 ) table 0))
  **  (UCharArray.missing_i ( &( "reachable" ) ) (value - coin ) 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
.

Definition essential_coins_partial_solve_wit_8 :=
forall (input: (@list Z)) (n: Z) (coins: Z) (sorted: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (value: Z) (answer: Z)  (PreH1 : (value <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (((@Zlength Z) (table)) = (limit + 1 ))) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000)))) (PreH10 : (limit = ((@Znth Z) ((n - 1 )) (sorted) (0)))) (PreH11 : (1 <= limit)) (PreH12 : (limit <= 25000)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (coin = ((@Znth Z) (i) (sorted) (0)))) (PreH16 : (1 <= coin)) (PreH17 : (coin <= limit)) (PreH18 : (coin <= value)) (PreH19 : (value <= (limit + 1 ))) (PreH20 : (1 <= answer)) (PreH21 : (answer <= (i + 1 ))) (PreH22 : (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer )) (PreH23 : (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit )) (PreH24 : ((Znth ((value - coin ) - 0 ) table 0) <> 0)),
  (UCharArray.seg ( &( "reachable" ) ) 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
|--
  “ (value <= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (((@Zlength Z) (table)) = (limit + 1 )) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= ((@Znth Z) (k) (sorted) (0))) /\ (((@Znth Z) (k) (sorted) (0)) <= 25000))) ”
  &&  “ (limit = ((@Znth Z) ((n - 1 )) (sorted) (0))) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = ((@Znth Z) (i) (sorted) (0))) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= value) ”
  &&  “ (value <= (limit + 1 )) ”
  &&  “ (1 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoney ((@sublist Z) (0) ((i + 1 )) (sorted)) answer ) ”
  &&  “ (MoneyTable ((@sublist Z) (0) (i) (sorted)) ((@sublist Z) (0) ((i + 1 )) (sorted)) table value limit ) ”
  &&  “ ((Znth ((value - coin ) - 0 ) table 0) <> 0) ”
  &&  (((( &( "reachable" ) ) + (value * sizeof(UCHAR)))) # UChar  |->_)
  **  (UCharArray.missing_i ( &( "reachable" ) ) value 0 (limit + 1 ) table )
  **  (IntArray.full coins n sorted )
  **  (UCharArray.undef_seg ( &( "reachable" ) ) (limit + 1 ) 25001 )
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
Axiom proof_of_essential_coins_safety_wit_1 : essential_coins_safety_wit_1.
Axiom proof_of_essential_coins_safety_wit_2 : essential_coins_safety_wit_2.
Axiom proof_of_essential_coins_safety_wit_3 : essential_coins_safety_wit_3.
Axiom proof_of_essential_coins_safety_wit_4 : essential_coins_safety_wit_4.
Axiom proof_of_essential_coins_safety_wit_5 : essential_coins_safety_wit_5.
Axiom proof_of_essential_coins_safety_wit_6 : essential_coins_safety_wit_6.
Axiom proof_of_essential_coins_safety_wit_7 : essential_coins_safety_wit_7.
Axiom proof_of_essential_coins_safety_wit_8 : essential_coins_safety_wit_8.
Axiom proof_of_essential_coins_safety_wit_9 : essential_coins_safety_wit_9.
Axiom proof_of_essential_coins_safety_wit_10 : essential_coins_safety_wit_10.
Axiom proof_of_essential_coins_safety_wit_11 : essential_coins_safety_wit_11.
Axiom proof_of_essential_coins_safety_wit_12 : essential_coins_safety_wit_12.
Axiom proof_of_essential_coins_safety_wit_13 : essential_coins_safety_wit_13.
Axiom proof_of_essential_coins_safety_wit_14 : essential_coins_safety_wit_14.
Axiom proof_of_essential_coins_safety_wit_15 : essential_coins_safety_wit_15.
Axiom proof_of_essential_coins_safety_wit_16 : essential_coins_safety_wit_16.
Axiom proof_of_essential_coins_safety_wit_17 : essential_coins_safety_wit_17.
Axiom proof_of_essential_coins_safety_wit_18 : essential_coins_safety_wit_18.
Axiom proof_of_essential_coins_safety_wit_19 : essential_coins_safety_wit_19.
Axiom proof_of_essential_coins_safety_wit_20 : essential_coins_safety_wit_20.
Axiom proof_of_essential_coins_safety_wit_21 : essential_coins_safety_wit_21.
Axiom proof_of_essential_coins_safety_wit_22 : essential_coins_safety_wit_22.
Axiom proof_of_essential_coins_entail_wit_1 : essential_coins_entail_wit_1.
Axiom proof_of_essential_coins_entail_wit_2 : essential_coins_entail_wit_2.
Axiom proof_of_essential_coins_entail_wit_3 : essential_coins_entail_wit_3.
Axiom proof_of_essential_coins_entail_wit_4 : essential_coins_entail_wit_4.
Axiom proof_of_essential_coins_entail_wit_5 : essential_coins_entail_wit_5.
Axiom proof_of_essential_coins_entail_wit_6_1 : essential_coins_entail_wit_6_1.
Axiom proof_of_essential_coins_entail_wit_6_2 : essential_coins_entail_wit_6_2.
Axiom proof_of_essential_coins_entail_wit_7_1 : essential_coins_entail_wit_7_1.
Axiom proof_of_essential_coins_entail_wit_7_2 : essential_coins_entail_wit_7_2.
Axiom proof_of_essential_coins_return_wit_1 : essential_coins_return_wit_1.
Axiom proof_of_essential_coins_partial_solve_wit_1 : essential_coins_partial_solve_wit_1.
Axiom proof_of_essential_coins_partial_solve_wit_2 : essential_coins_partial_solve_wit_2.
Axiom proof_of_essential_coins_partial_solve_wit_3 : essential_coins_partial_solve_wit_3.
Axiom proof_of_essential_coins_partial_solve_wit_4 : essential_coins_partial_solve_wit_4.
Axiom proof_of_essential_coins_partial_solve_wit_5 : essential_coins_partial_solve_wit_5.
Axiom proof_of_essential_coins_partial_solve_wit_6 : essential_coins_partial_solve_wit_6.
Axiom proof_of_essential_coins_partial_solve_wit_7 : essential_coins_partial_solve_wit_7.
Axiom proof_of_essential_coins_partial_solve_wit_8 : essential_coins_partial_solve_wit_8.

End VC_Correct.
