From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.Algorithms.optimized_selection_sort.optimized_selection_sort_lib.
Local Open Scope sac.

Module Specs.
Module optimized_selection_sort.
Definition default : naive_C_Rules.Spec ([ * i32; i32], void)%ctype :=
  fun F =>
ALL (input: (@list Z)),
HoareFun ([ * i32; i32], void)%ctype
  (fun '((_ as a), (_ as n)) =>
  (“ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  (IntArray.full a n input )))
  (fun '((_ as a), (_ as n)) (_ : unit) =>
  (EX (output: (@list Z)) ,
  “ (optimized_selection_sort_result input output ) ”
  &&  (IntArray.full a n output )))
  F.
End optimized_selection_sort.
End Specs.

Module FnPtrSpec.
Module optimized_selection_sort.
Definition default : Assertion :=
  func_ptr_spec ( &( "optimized_selection_sort" ) ) Specs.optimized_selection_sort.default.
End optimized_selection_sort.
End FnPtrSpec.

(*----- Function optimized_selection_sort -----*)

Definition optimized_selection_sort_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition optimized_selection_sort_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (cur)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i < INT_MAX)) (PreH8 : (Permutation input cur )) (PreH9 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition optimized_selection_sort_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)) (PreH4 : (((@Zlength Z) (cur)) = n)) (PreH5 : (0 <= i)) (PreH6 : (i <= n)) (PreH7 : (i < INT_MAX)) (PreH8 : (Permutation input cur )) (PreH9 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH10 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition optimized_selection_sort_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "min_index" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition optimized_selection_sort_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "min_index" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition optimized_selection_sort_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) < (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min_index" ) )) # Int  |-> j)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition optimized_selection_sort_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) < (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min_index" ) )) # Int  |-> j)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition optimized_selection_sort_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) >= (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min_index" ) )) # Int  |-> min_index)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition optimized_selection_sort_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) >= (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min_index" ) )) # Int  |-> min_index)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition optimized_selection_sort_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n ((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition optimized_selection_sort_safety_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n ((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition optimized_selection_sort_safety_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition optimized_selection_sort_safety_wit_13 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition optimized_selection_sort_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)),
  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
|--
  EX (cur: (@list Z))  (i: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (i < INT_MAX) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < 0)) /\ (0 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (input) (0)) <= ((@Znth Z) (q) (input) (0)))) ”
  &&  “ (increasing ((@sublist Z) (0) (0) (input)) ) ”
  &&  “ (Permutation input input ) ”
  &&  emp
).

Definition optimized_selection_sort_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < 0)) /\ (0 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (input) (0)) <= ((@Znth Z) (q) (input) (0))))
.

Definition optimized_selection_sort_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)),
  (increasing ((@sublist Z) (0) (0) (input)) )
.

Definition optimized_selection_sort_entail_wit_1_split_goal_3 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (0 <= n)) (PreH2 : (n <= INT_MAX)) (PreH3 : (((@Zlength Z) (input)) = n)),
  (Permutation input input )
.

Definition optimized_selection_sort_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  ((( &( "j" ) )) # Int  |-> (i + 1 ))
  **  ((( &( "min_index" ) )) # Int  |-> i)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full a n cur )
|--
  EX (cur_2: (@list Z))  (i_2: Z)  (min_index: Z)  (j: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ ((i_2 + 1 ) < n) ”
  &&  “ (i_2 <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i_2 + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (cur_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur_2) (0)) <= ((@Znth Z) (q) (cur_2) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i_2) (j) (cur_2)) ((@Znth Z) (min_index) (cur_2) (0)) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "min_index" ) )) # Int  |-> min_index)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (IntArray.full a n cur_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  TT && emp 
|--
  “ (selection_minimum ((@sublist Z) (i) ((i + 1 )) (cur)) ((@Znth Z) (i) (cur) (0)) ) ”
  &&  emp
).

Definition optimized_selection_sort_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  (selection_minimum ((@sublist Z) (i) ((i + 1 )) (cur)) ((@Znth Z) (i) (cur) (0)) )
.

Definition optimized_selection_sort_entail_wit_3_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) < (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min_index" ) )) # Int  |-> j)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (cur_2: (@list Z))  (i_2: Z)  (min_index_2: Z)  (j_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ ((i_2 + 1 ) < n) ”
  &&  “ (i_2 <= min_index_2) ”
  &&  “ (min_index_2 < j_2) ”
  &&  “ ((i_2 + 1 ) <= j_2) ”
  &&  “ (j_2 <= n) ”
  &&  “ (Permutation input cur_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (cur_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur_2) (0)) <= ((@Znth Z) (q) (cur_2) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i_2) (j_2) (cur_2)) ((@Znth Z) (min_index_2) (cur_2) (0)) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "min_index" ) )) # Int  |-> min_index_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full a n cur_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) < (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  TT && emp 
|--
  “ (selection_minimum ((@sublist Z) (i) ((j + 1 )) (cur)) ((@Znth Z) (j) (cur) (0)) ) ”
  &&  emp
).

Definition optimized_selection_sort_entail_wit_3_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) < (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (selection_minimum ((@sublist Z) (i) ((j + 1 )) (cur)) ((@Znth Z) (j) (cur) (0)) )
.

Definition optimized_selection_sort_entail_wit_3_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) >= (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "min_index" ) )) # Int  |-> min_index)
  **  ((( &( "j" ) )) # Int  |-> (j + 1 ))
|--
  EX (cur_2: (@list Z))  (i_2: Z)  (min_index_2: Z)  (j_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ ((i_2 + 1 ) < n) ”
  &&  “ (i_2 <= min_index_2) ”
  &&  “ (min_index_2 < j_2) ”
  &&  “ ((i_2 + 1 ) <= j_2) ”
  &&  “ (j_2 <= n) ”
  &&  “ (Permutation input cur_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (cur_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur_2) (0)) <= ((@Znth Z) (q) (cur_2) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i_2) (j_2) (cur_2)) ((@Znth Z) (min_index_2) (cur_2) (0)) ) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "min_index" ) )) # Int  |-> min_index_2)
  **  ((( &( "j" ) )) # Int  |-> j_2)
  **  (IntArray.full a n cur_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) >= (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  TT && emp 
|--
  “ (selection_minimum ((@sublist Z) (i) ((j + 1 )) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  emp
).

Definition optimized_selection_sort_entail_wit_3_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : ((Znth j cur 0) >= (Znth min_index cur 0))) (PreH2 : (j < n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (selection_minimum ((@sublist Z) (i) ((j + 1 )) (cur)) ((@Znth Z) (min_index) (cur) (0)) )
.

Definition optimized_selection_sort_entail_wit_4_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n ((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
|--
  EX (cur_2: (@list Z))  (i_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (i_2 < INT_MAX) ”
  &&  “ (Permutation input cur_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (cur_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur_2) (0)) <= ((@Znth Z) (q) (cur_2) (0)))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full a n cur_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))))) = n)) (PreH2 : (min_index <> i)) (PreH3 : (j >= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (((@Zlength Z) (cur)) = n)) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur )) (PreH15 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH17 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (i + 1 ))) /\ ((i + 1 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur))))) (0)))) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))))) ) ”
  &&  “ (Permutation input ((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))) ) ”
  &&  emp
).

Definition optimized_selection_sort_entail_wit_4_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))))) = n)) (PreH2 : (min_index <> i)) (PreH3 : (j >= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (((@Zlength Z) (cur)) = n)) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur )) (PreH15 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH17 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (i + 1 ))) /\ ((i + 1 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur))))) (0)) <= ((@Znth Z) (q) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur))))) (0))))
.

Definition optimized_selection_sort_entail_wit_4_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))))) = n)) (PreH2 : (min_index <> i)) (PreH3 : (j >= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (((@Zlength Z) (cur)) = n)) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur )) (PreH15 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH17 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (increasing ((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))))) )
.

Definition optimized_selection_sort_entail_wit_4_1_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (((@Zlength Z) (((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))))) = n)) (PreH2 : (min_index <> i)) (PreH3 : (j >= n)) (PreH4 : (0 <= n)) (PreH5 : (n <= INT_MAX)) (PreH6 : (((@Zlength Z) (input)) = n)) (PreH7 : (((@Zlength Z) (cur)) = n)) (PreH8 : (0 <= i)) (PreH9 : ((i + 1 ) < n)) (PreH10 : (i <= min_index)) (PreH11 : (min_index < j)) (PreH12 : ((i + 1 ) <= j)) (PreH13 : (j <= n)) (PreH14 : (Permutation input cur )) (PreH15 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH16 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH17 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (Permutation input ((@replace_Znth Z) (min_index) ((Znth i cur 0)) (((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)))) )
.

Definition optimized_selection_sort_entail_wit_4_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> (i + 1 ))
  **  (IntArray.full a n cur )
|--
  EX (cur_2: (@list Z))  (i_2: Z) ,
  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur_2)) = n) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 <= n) ”
  &&  “ (i_2 < INT_MAX) ”
  &&  “ (Permutation input cur_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) (i_2) (cur_2)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i_2)) /\ (i_2 <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur_2) (0)) <= ((@Znth Z) (q) (cur_2) (0)))) ”
  &&  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  (IntArray.full a n cur_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (i + 1 ))) /\ ((i + 1 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (cur)) ) ”
  &&  emp
).

Definition optimized_selection_sort_entail_wit_4_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (i + 1 ))) /\ ((i + 1 ) <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))
.

Definition optimized_selection_sort_entail_wit_4_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index = i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (increasing ((@sublist Z) (0) ((i + 1 )) (cur)) )
.

Definition optimized_selection_sort_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  (IntArray.full a n cur )
|--
  EX (output: (@list Z)) ,
  “ (optimized_selection_sort_result input output ) ”
  &&  (IntArray.full a n output )
) \/
(
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  TT && emp 
|--
  “ (optimized_selection_sort_result input cur ) ”
  &&  emp
).

Definition optimized_selection_sort_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (cur: (@list Z)) (i: Z)  (PreH1 : ((i + 1 ) >= n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : (i <= n)) (PreH8 : (i < INT_MAX)) (PreH9 : (Permutation input cur )) (PreH10 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH11 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))),
  (optimized_selection_sort_result input cur )
.

Definition optimized_selection_sort_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= min_index)) (PreH9 : (min_index < j)) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j <= n)) (PreH12 : (Permutation input cur )) (PreH13 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH15 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
|--
  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |-> (Znth j cur 0))
  **  (IntArray.missing_i a j 0 n cur )
.

Definition optimized_selection_sort_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (j < n)) (PreH2 : (0 <= n)) (PreH3 : (n <= INT_MAX)) (PreH4 : (((@Zlength Z) (input)) = n)) (PreH5 : (((@Zlength Z) (cur)) = n)) (PreH6 : (0 <= i)) (PreH7 : ((i + 1 ) < n)) (PreH8 : (i <= min_index)) (PreH9 : (min_index < j)) (PreH10 : ((i + 1 ) <= j)) (PreH11 : (j <= n)) (PreH12 : (Permutation input cur )) (PreH13 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH15 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
|--
  “ (j < n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  (((a + (min_index * sizeof(INT)))) # Int  |-> (Znth min_index cur 0))
  **  (IntArray.missing_i a min_index 0 n cur )
.

Definition optimized_selection_sort_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
|--
  “ (min_index <> i) ”
  &&  “ (j >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i cur 0))
  **  (IntArray.missing_i a i 0 n cur )
.

Definition optimized_selection_sort_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
|--
  “ (min_index <> i) ”
  &&  “ (j >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  (((a + (min_index * sizeof(INT)))) # Int  |-> (Znth min_index cur 0))
  **  (IntArray.missing_i a min_index 0 n cur )
.

Definition optimized_selection_sort_partial_solve_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n cur )
|--
  “ (min_index <> i) ”
  &&  “ (j >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a i 0 n cur )
.

Definition optimized_selection_sort_partial_solve_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (cur: (@list Z)) (i: Z) (min_index: Z) (j: Z)  (PreH1 : (min_index <> i)) (PreH2 : (j >= n)) (PreH3 : (0 <= n)) (PreH4 : (n <= INT_MAX)) (PreH5 : (((@Zlength Z) (input)) = n)) (PreH6 : (((@Zlength Z) (cur)) = n)) (PreH7 : (0 <= i)) (PreH8 : ((i + 1 ) < n)) (PreH9 : (i <= min_index)) (PreH10 : (min_index < j)) (PreH11 : ((i + 1 ) <= j)) (PreH12 : (j <= n)) (PreH13 : (Permutation input cur )) (PreH14 : (increasing ((@sublist Z) (0) (i) (cur)) )) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0))))) (PreH16 : (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) )),
  (IntArray.full a n ((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)) )
|--
  “ (min_index <> i) ”
  &&  “ (j >= n) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= INT_MAX) ”
  &&  “ (((@Zlength Z) (input)) = n) ”
  &&  “ (((@Zlength Z) (cur)) = n) ”
  &&  “ (0 <= i) ”
  &&  “ ((i + 1 ) < n) ”
  &&  “ (i <= min_index) ”
  &&  “ (min_index < j) ”
  &&  “ ((i + 1 ) <= j) ”
  &&  “ (j <= n) ”
  &&  “ (Permutation input cur ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (cur)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i <= q)) /\ (q < n)) -> (((@Znth Z) (p) (cur) (0)) <= ((@Znth Z) (q) (cur) (0)))) ”
  &&  “ (selection_minimum ((@sublist Z) (i) (j) (cur)) ((@Znth Z) (min_index) (cur) (0)) ) ”
  &&  (((a + (min_index * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a min_index 0 n ((@replace_Znth Z) (i) ((Znth min_index cur 0)) (cur)) )
.

Module Type VC_Correct.


Axiom proof_of_optimized_selection_sort_safety_wit_1 : optimized_selection_sort_safety_wit_1.
Axiom proof_of_optimized_selection_sort_safety_wit_2 : optimized_selection_sort_safety_wit_2.
Axiom proof_of_optimized_selection_sort_safety_wit_3 : optimized_selection_sort_safety_wit_3.
Axiom proof_of_optimized_selection_sort_safety_wit_4 : optimized_selection_sort_safety_wit_4.
Axiom proof_of_optimized_selection_sort_safety_wit_5 : optimized_selection_sort_safety_wit_5.
Axiom proof_of_optimized_selection_sort_safety_wit_6 : optimized_selection_sort_safety_wit_6.
Axiom proof_of_optimized_selection_sort_safety_wit_7 : optimized_selection_sort_safety_wit_7.
Axiom proof_of_optimized_selection_sort_safety_wit_8 : optimized_selection_sort_safety_wit_8.
Axiom proof_of_optimized_selection_sort_safety_wit_9 : optimized_selection_sort_safety_wit_9.
Axiom proof_of_optimized_selection_sort_safety_wit_10 : optimized_selection_sort_safety_wit_10.
Axiom proof_of_optimized_selection_sort_safety_wit_11 : optimized_selection_sort_safety_wit_11.
Axiom proof_of_optimized_selection_sort_safety_wit_12 : optimized_selection_sort_safety_wit_12.
Axiom proof_of_optimized_selection_sort_safety_wit_13 : optimized_selection_sort_safety_wit_13.
Axiom proof_of_optimized_selection_sort_entail_wit_1 : optimized_selection_sort_entail_wit_1.
Axiom proof_of_optimized_selection_sort_entail_wit_2 : optimized_selection_sort_entail_wit_2.
Axiom proof_of_optimized_selection_sort_entail_wit_3_1 : optimized_selection_sort_entail_wit_3_1.
Axiom proof_of_optimized_selection_sort_entail_wit_3_2 : optimized_selection_sort_entail_wit_3_2.
Axiom proof_of_optimized_selection_sort_entail_wit_4_1 : optimized_selection_sort_entail_wit_4_1.
Axiom proof_of_optimized_selection_sort_entail_wit_4_2 : optimized_selection_sort_entail_wit_4_2.
Axiom proof_of_optimized_selection_sort_return_wit_1 : optimized_selection_sort_return_wit_1.
Axiom proof_of_optimized_selection_sort_partial_solve_wit_1 : optimized_selection_sort_partial_solve_wit_1.
Axiom proof_of_optimized_selection_sort_partial_solve_wit_2 : optimized_selection_sort_partial_solve_wit_2.
Axiom proof_of_optimized_selection_sort_partial_solve_wit_3 : optimized_selection_sort_partial_solve_wit_3.
Axiom proof_of_optimized_selection_sort_partial_solve_wit_4 : optimized_selection_sort_partial_solve_wit_4.
Axiom proof_of_optimized_selection_sort_partial_solve_wit_5 : optimized_selection_sort_partial_solve_wit_5.
Axiom proof_of_optimized_selection_sort_partial_solve_wit_6 : optimized_selection_sort_partial_solve_wit_6.

End VC_Correct.
