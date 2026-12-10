From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P014_1784A_monsters_easy_version_lib.
Local Open Scope sac.

Module Specs.
Module solver.
Definition default : naive_C_Rules.Spec ([ * i32; i32], i64)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], i64)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input))))) ”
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
  &&  “ (FullPreparationSpecBridge contents sorted ) ”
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
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  ((( &( "spent" ) )) # Int64  |->_)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  ((( &( "kept" ) )) # Int  |->_)
  **  ((( &( "spent" ) )) # Int64  |-> 0)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "kept" ) )) # Int  |-> 0)
  **  ((( &( "spent" ) )) # Int64  |-> 0)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition solver_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullPreparationSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= kept)) (PreH13 : (kept <= i)) (PreH14 : (0 <= spent)) (PreH15 : (spent <= (i * n ))) (PreH16 : (PrefixGreedyState input sorted i kept spent )),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "spent" ) )) # Int64  |-> spent)
  **  (IntArray.full a n sorted )
|--
  “ ((kept + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (kept + 1 )) ”
.

Definition solver_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullPreparationSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= kept)) (PreH13 : (kept <= i)) (PreH14 : (0 <= spent)) (PreH15 : (spent <= (i * n ))) (PreH16 : (PrefixGreedyState input sorted i kept spent )),
  ((( &( "next" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "spent" ) )) # Int64  |-> spent)
  **  (IntArray.full a n sorted )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "next" ) )) # Int  |-> (Znth i sorted 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "spent" ) )) # Int64  |-> spent)
|--
  “ ((spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) )) ”
.

Definition solver_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "next" ) )) # Int  |-> (Znth i sorted 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "spent" ) )) # Int64  |-> spent)
|--
  “ (((Znth i sorted 0) - (Znth i sorted 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i sorted 0) - (Znth i sorted 0) )) ”
.

Definition solver_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "next" ) )) # Int  |-> (kept + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "spent" ) )) # Int64  |-> spent)
|--
  “ ((spent + ((Znth i sorted 0) - (kept + 1 ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (spent + ((Znth i sorted 0) - (kept + 1 ) ) )) ”
.

Definition solver_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "next" ) )) # Int  |-> (kept + 1 ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> kept)
  **  ((( &( "spent" ) )) # Int64  |-> spent)
|--
  “ (((Znth i sorted 0) - (kept + 1 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth i sorted 0) - (kept + 1 ) )) ”
.

Definition solver_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> (Znth i sorted 0))
  **  ((( &( "spent" ) )) # Int64  |-> (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> (Znth i sorted 0))
  **  ((( &( "spent" ) )) # Int64  |-> (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_safety_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> (kept + 1 ))
  **  ((( &( "spent" ) )) # Int64  |-> (spent + ((Znth i sorted 0) - (kept + 1 ) ) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition solver_safety_wit_13 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "kept" ) )) # Int  |-> (kept + 1 ))
  **  ((( &( "spent" ) )) # Int64  |-> (spent + ((Znth i sorted 0) - (kept + 1 ) ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition solver_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FullPreparationSpecBridge input sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= n))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * n )) ”
  &&  “ (PrefixGreedyState input sorted_2 0 0 0 ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  TT && emp 
|--
  “ (PrefixGreedyState input sorted 0 0 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n))) ”
  &&  emp
).

Definition solver_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  (PrefixGreedyState input sorted 0 0 0 )
.

Definition solver_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : (((@Zlength Z) (sorted)) = n)) (PreH4 : (FullPreparationSpecBridge input sorted )) (PreH5 : (n = ((@Zlength Z) (input)))) (PreH6 : (1 <= ((@Zlength Z) (input)))) (PreH7 : (((@Zlength Z) (input)) <= 200000)) (PreH8 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))
.

Definition solver_entail_wit_2_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FullPreparationSpecBridge input sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (Znth i sorted 0)) ”
  &&  “ ((Znth i sorted 0) <= (i + 1 )) ”
  &&  “ (0 <= (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) )) ”
  &&  “ ((spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) <= ((i + 1 ) * n )) ”
  &&  “ (PrefixGreedyState input sorted_2 (i + 1 ) (Znth i sorted 0) (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  TT && emp 
|--
  “ (PrefixGreedyState input sorted (i + 1 ) (Znth i sorted 0) (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) ) ”
  &&  “ ((spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) <= ((i + 1 ) * n )) ”
  &&  emp
).

Definition solver_entail_wit_2_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (PrefixGreedyState input sorted (i + 1 ) (Znth i sorted 0) (spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) )
.

Definition solver_entail_wit_2_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  ((spent + ((Znth i sorted 0) - (Znth i sorted 0) ) ) <= ((i + 1 ) * n ))
.

Definition solver_entail_wit_2_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  EX (sorted_2: (@list Z)) ,
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted_2)) = n) ”
  &&  “ (Permutation input sorted_2 ) ”
  &&  “ (increasing sorted_2 ) ”
  &&  “ (FullPreparationSpecBridge input sorted_2 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted_2 0)) /\ ((Znth k sorted_2 0) <= n))) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (kept + 1 )) ”
  &&  “ ((kept + 1 ) <= (i + 1 )) ”
  &&  “ (0 <= (spent + ((Znth i sorted 0) - (kept + 1 ) ) )) ”
  &&  “ ((spent + ((Znth i sorted 0) - (kept + 1 ) ) ) <= ((i + 1 ) * n )) ”
  &&  “ (PrefixGreedyState input sorted_2 (i + 1 ) (kept + 1 ) (spent + ((Znth i sorted 0) - (kept + 1 ) ) ) ) ”
  &&  (IntArray.full a n sorted_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  TT && emp 
|--
  “ (PrefixGreedyState input sorted (i + 1 ) (kept + 1 ) (spent + ((Znth i sorted 0) - (kept + 1 ) ) ) ) ”
  &&  “ ((spent + ((Znth i sorted 0) - (kept + 1 ) ) ) <= ((i + 1 ) * n )) ”
  &&  emp
).

Definition solver_entail_wit_2_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (PrefixGreedyState input sorted (i + 1 ) (kept + 1 ) (spent + ((Znth i sorted 0) - (kept + 1 ) ) ) )
.

Definition solver_entail_wit_2_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  ((spent + ((Znth i sorted 0) - (kept + 1 ) ) ) <= ((i + 1 ) * n ))
.

Definition solver_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullPreparationSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= kept)) (PreH13 : (kept <= i)) (PreH14 : (0 <= spent)) (PreH15 : (spent <= (i * n ))) (PreH16 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  EX (post: (@list Z)) ,
  “ (Spec input spent ) ”
  &&  (IntArray.full a n post )
) \/
(
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullPreparationSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= kept)) (PreH13 : (kept <= i)) (PreH14 : (0 <= spent)) (PreH15 : (spent <= (i * n ))) (PreH16 : (PrefixGreedyState input sorted i kept spent )),
  TT && emp 
|--
  “ (Spec input spent ) ”
  &&  emp
).

Definition solver_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : (i >= n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullPreparationSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= kept)) (PreH13 : (kept <= i)) (PreH14 : (0 <= spent)) (PreH15 : (spent <= (i * n ))) (PreH16 : (PrefixGreedyState input sorted i kept spent )),
  (Spec input spent )
.

Definition solver_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (n = ((@Zlength Z) (input)))) (PreH2 : (1 <= ((@Zlength Z) (input)))) (PreH3 : (((@Zlength Z) (input)) <= 200000)) (PreH4 : forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input)))))),
  (IntArray.full a n input )
|--
  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= ((@Zlength Z) (input))) ”
  &&  “ (((@Zlength Z) (input)) <= 200000) ”
  &&  “ forall (i : Z), (((0 <= i) /\ (i < ((@Zlength Z) (input)))) -> ((1 <= (Znth i input 0)) /\ ((Znth i input 0) <= ((@Zlength Z) (input))))) ”
  &&  (IntArray.full a n input )
.

Definition solver_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : (i < n)) (PreH2 : (n = ((@Zlength Z) (input)))) (PreH3 : (1 <= n)) (PreH4 : (n <= 200000)) (PreH5 : (((@Zlength Z) (sorted)) = n)) (PreH6 : (Permutation input sorted )) (PreH7 : (increasing sorted )) (PreH8 : (FullPreparationSpecBridge input sorted )) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH10 : (0 <= i)) (PreH11 : (i <= n)) (PreH12 : (0 <= kept)) (PreH13 : (kept <= i)) (PreH14 : (0 <= spent)) (PreH15 : (spent <= (i * n ))) (PreH16 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FullPreparationSpecBridge input sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= kept) ”
  &&  “ (kept <= i) ”
  &&  “ (0 <= spent) ”
  &&  “ (spent <= (i * n )) ”
  &&  “ (PrefixGreedyState input sorted i kept spent ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
.

Definition solver_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  “ ((kept + 1 ) > (Znth i sorted 0)) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FullPreparationSpecBridge input sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= kept) ”
  &&  “ (kept <= i) ”
  &&  “ (0 <= spent) ”
  &&  “ (spent <= (i * n )) ”
  &&  “ (PrefixGreedyState input sorted i kept spent ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
.

Definition solver_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) > (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  “ ((kept + 1 ) > (Znth i sorted 0)) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FullPreparationSpecBridge input sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= kept) ”
  &&  “ (kept <= i) ”
  &&  “ (0 <= spent) ”
  &&  “ (spent <= (i * n )) ”
  &&  “ (PrefixGreedyState input sorted i kept spent ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i sorted 0))
  **  (IntArray.missing_i a i 0 n sorted )
.

Definition solver_partial_solve_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (sorted: (@list Z)) (i: Z) (kept: Z) (spent: Z)  (PreH1 : ((kept + 1 ) <= (Znth i sorted 0))) (PreH2 : (i < n)) (PreH3 : (n = ((@Zlength Z) (input)))) (PreH4 : (1 <= n)) (PreH5 : (n <= 200000)) (PreH6 : (((@Zlength Z) (sorted)) = n)) (PreH7 : (Permutation input sorted )) (PreH8 : (increasing sorted )) (PreH9 : (FullPreparationSpecBridge input sorted )) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n)))) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= kept)) (PreH14 : (kept <= i)) (PreH15 : (0 <= spent)) (PreH16 : (spent <= (i * n ))) (PreH17 : (PrefixGreedyState input sorted i kept spent )),
  (IntArray.full a n sorted )
|--
  “ ((kept + 1 ) <= (Znth i sorted 0)) ”
  &&  “ (i < n) ”
  &&  “ (n = ((@Zlength Z) (input))) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 200000) ”
  &&  “ (((@Zlength Z) (sorted)) = n) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ (FullPreparationSpecBridge input sorted ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < n)) -> ((1 <= (Znth k sorted 0)) /\ ((Znth k sorted 0) <= n))) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= kept) ”
  &&  “ (kept <= i) ”
  &&  “ (0 <= spent) ”
  &&  “ (spent <= (i * n )) ”
  &&  “ (PrefixGreedyState input sorted i kept spent ) ”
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
Axiom proof_of_solver_safety_wit_11 : solver_safety_wit_11.
Axiom proof_of_solver_safety_wit_12 : solver_safety_wit_12.
Axiom proof_of_solver_safety_wit_13 : solver_safety_wit_13.
Axiom proof_of_solver_entail_wit_1 : solver_entail_wit_1.
Axiom proof_of_solver_entail_wit_2_1 : solver_entail_wit_2_1.
Axiom proof_of_solver_entail_wit_2_2 : solver_entail_wit_2_2.
Axiom proof_of_solver_return_wit_1 : solver_return_wit_1.
Axiom proof_of_solver_partial_solve_wit_1 : solver_partial_solve_wit_1.
Axiom proof_of_solver_partial_solve_wit_2 : solver_partial_solve_wit_2.
Axiom proof_of_solver_partial_solve_wit_3 : solver_partial_solve_wit_3.
Axiom proof_of_solver_partial_solve_wit_4 : solver_partial_solve_wit_4.
Axiom proof_of_solver_partial_solve_wit_5 : solver_partial_solve_wit_5.

End VC_Correct.
