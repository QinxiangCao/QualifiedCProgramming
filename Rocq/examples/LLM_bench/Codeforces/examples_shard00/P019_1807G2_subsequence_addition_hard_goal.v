From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P019_1807G2_subsequence_addition_hard_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i32)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i32)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000))) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) retval =>
  (EX (post: (@list Z)) ,
  “ (Spec input retval ) ”
  &&  (IntArray.full a n post )))
  F.
End solver.
Module qsort.
Definition default : naive_C_Rules.Spec ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype :=
  fun F =>
ALL (contents: (@list Z)),
HoareFun ([ * i32; u32; u32;  * (fn ( * void,  * void) i32)], void)%ctype
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) =>
  (“ (nmemb = ((@Zlength Z) (contents))) ”
  &&  (IntArray.full base nmemb contents )))
  (fun '((_ as base), ((_ as nmemb), ((_ as size), (_ as compar)))) (_ : unit) =>
  (EX (sorted: (@list Z)) ,
  “ (Permutation contents sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = nmemb) ”
  &&  “ (FullDecisionSpecBridge contents sorted ) ”
  &&  (IntArray.full base nmemb sorted )))
  F.
End qsort.
End Specs.

Module FnPtrSpec.
Module solver.
Definition default : Assertion :=
  func_ptr_spec ( &( "solver" ) ) Specs.solver.default.
End solver.
Module qsort.
Definition default : Assertion :=
  func_ptr_spec ( &( "qsort" ) ) Specs.qsort.default.
End qsort.
End FnPtrSpec.

(*----- Function cmp_int -----*)

(*----- Function solver -----*)

Definition solver_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullDecisionSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullDecisionSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) <> 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) = 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  ((( &( "sum" ) )) # Int64  |->_)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) = 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "sum" ) )) # Int64  |-> 1)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) > sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
|--
  “ ((sum + (Znth i sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (sum + (Znth i sorted 0) )) ”
.

Definition solver_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum + (Znth i sorted 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "sum" ) )) # Int64  |-> (sum + (Znth i sorted 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullDecisionSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (1 <= sum)) (PreH13 : (sum <= (200000 * i ))) (PreH14 : (PrefixAdditionState sorted i sum )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "sum" ) )) # Int64  |-> sum)
  **  (IntArray.full a n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) = 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FullDecisionSpecBridge input sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= 200000))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (200000 * 1 )) ”
  &&  “ (PrefixAdditionState sorted_2 1 1 ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) = 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  TT && emp 
|--
  “ (PrefixAdditionState sorted 1 1 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) = 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (PrefixAdditionState sorted 1 1 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) = 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))
.

Definition solver_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FullDecisionSpecBridge input sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= 200000))) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (1 <= (sum + (Znth i sorted 0) )) ”
  &&  “ ((sum + (Znth i sorted 0) ) <= (200000 * (i + 1 ) )) ”
  &&  “ (PrefixAdditionState sorted_2 (i + 1 ) (sum + (Znth i sorted 0) ) ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  TT && emp 
|--
  “ (PrefixAdditionState sorted (i + 1 ) (sum + (Znth i sorted 0) ) ) ”
  &&  emp
).

Definition solver_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (PrefixAdditionState sorted (i + 1 ) (sum + (Znth i sorted 0) ) )
.

Definition solver_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullDecisionSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (1 <= sum)) (PreH13 : (sum <= (200000 * i ))) (PreH14 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
|--
  EX (post: (@list Z)) ,
  “ (Spec input 1 ) ”
  &&  (IntArray.full a n post )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullDecisionSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (1 <= sum)) (PreH13 : (sum <= (200000 * i ))) (PreH14 : (PrefixAdditionState sorted i sum )),
  TT && emp 
|--
  “ (Spec input 1 ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullDecisionSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (1 <= sum)) (PreH13 : (sum <= (200000 * i ))) (PreH14 : (PrefixAdditionState sorted i sum )),
  (Spec input 1 )
.

Definition solver_return_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) > sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
|--
  EX (post: (@list Z)) ,
  “ (Spec input 0 ) ”
  &&  (IntArray.full a n post )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) > sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  TT && emp 
|--
  “ (Spec input 0 ) ”
  &&  emp
).

Definition solver_return_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) > sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (Spec input 0 )
.

Definition solver_return_wit_3 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) <> 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n sorted )
|--
  EX (post: (@list Z)) ,
  “ (Spec input 0 ) ”
  &&  (IntArray.full a n post )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) <> 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  TT && emp 
|--
  “ (Spec input 0 ) ”
  &&  emp
).

Definition solver_return_wit_3_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : ((Znth 0 sorted 0) <> 1)) (PreH2 : (Permutation input sorted )) (PreH3 : (increasing sorted )) (PreH4 : (((@Zlength Z) (sorted)) = n)) (PreH5 : (FullDecisionSpecBridge input sorted )) (PreH6 : (n = ((@Zlength Z) (input)))) (PreH7 : (1 <= ((@Zlength Z) (input)))) (PreH8 : (((@Zlength Z) (input)) <= 200000)) (PreH9 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (Spec input 0 )
.

Definition solver_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n input )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000))) ”
  &&  (IntArray.full a n input )
.

Definition solver_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullDecisionSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000)))),
  (IntArray.full a n sorted )
|--
  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (FullDecisionSpecBridge input sorted ) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= 200000))) ”
  &&  (((a + (0 * sizeof(INT)))) # Int  |-> (Znth 0 sorted 0))
  **  (IntArray.missing_i a 0 0 n sorted )
.

Definition solver_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullDecisionSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH10 : (1 <= i)) (PreH11 : (i <= n)) (PreH12 : (1 <= sum)) (PreH13 : (sum <= (200000 * i ))) (PreH14 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FullDecisionSpecBridge input sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= sum) ”
  &&  “ (sum <= (200000 * i )) ”
  &&  “ (PrefixAdditionState sorted i sum ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
.

Definition solver_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (sum: Z)  (PreH1 : ((Znth i sorted 0) <= sum)) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullDecisionSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000)))) (PreH11 : (1 <= i)) (PreH12 : (i <= n)) (PreH13 : (1 <= sum)) (PreH14 : (sum <= (200000 * i ))) (PreH15 : (PrefixAdditionState sorted i sum )),
  (IntArray.full a n sorted )
|--
  “ ((Znth i sorted 0) <= sum) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FullDecisionSpecBridge input sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= 200000))) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (1 <= sum) ”
  &&  “ (sum <= (200000 * i )) ”
  &&  “ (PrefixAdditionState sorted i sum ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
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
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2 : solver_entail_wit_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_return_wit_2 : solver_return_wit_2.
Axiom proof_of_solver_return_wit_3 : solver_return_wit_3.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.

End VC_Correct.
