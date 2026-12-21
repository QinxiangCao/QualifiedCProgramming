From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020 Require Import P5020_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2018.P5020 Require Import P5020_c_program_spec.
Import P5020_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2018.P5020.P5020_lib.
Local Open Scope sac_scope.

(*----- Function sort_coins -----*)

Definition sort_coins_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (25000)) input )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n input )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_coins_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= i)) (PreH4 : (i < n)) (PreH5 : (0 <= j)) (PreH6 : (j <= i)) (PreH7 : (1 <= x)) (PreH8 : (x <= 25000)) (PreH9 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH10 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH11 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH12 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH13 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH14 : ((@Forall Z) (Z.le (1)) current )) (PreH15 : ((@Forall Z) (Z.ge (25000)) current )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n current )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_coins_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n current )
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_coins_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
  **  (IntArray.full a n current )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_coins_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_coins_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_coins_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ ((j - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j - 1 )) ”
.

Definition sort_coins_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "x" ) )) # Int  |-> x)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_coins_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) (x) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_coins_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) (x) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_coins_safety_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) (x) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition sort_coins_safety_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) (x) (current)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_coins_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (25000)) input )),
  (IntArray.full a n input )
|--
  EX (current: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (Permutation input current ) ”
  &&  “ (increasing ((@sublist Z) (0) (1) (current)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (IntArray.full a n current )
) \/
(
forall (input: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (25000)) input )),
  TT && emp 
|--
  “ (increasing ((@sublist Z) (0) (1) (input)) ) ”
  &&  “ (Permutation input input ) ”
  &&  emp
).

Definition sort_coins_entail_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (25000)) input )),
  (increasing ((@sublist Z) (0) (1) (input)) )
.

Definition sort_coins_entail_wit_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) input )) (PreH4 : ((@Forall Z) (Z.ge (25000)) input )),
  (Permutation input input )
.

Definition sort_coins_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= i) ”
  &&  “ (1 <= (Znth i current 0)) ”
  &&  “ ((Znth i current 0) <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) (i) ((Znth i current 0)) (current_2)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (current_2)) ) ”
  &&  “ (increasing ((@sublist Z) ((i + 1 )) ((i + 1 )) (current_2)) ) ”
  &&  “ forall (p : Z), (((i < p) /\ (p <= i)) -> ((Znth i current 0) < (Znth p current_2 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i < q)) /\ (q <= i)) -> ((Znth p current_2 0) <= (Znth q current_2 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current_2 ) ”
  &&  (IntArray.full a n current_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  TT && emp 
|--
  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0))) ”
  &&  “ forall (p : Z), (((i < p) /\ (p <= i)) -> ((Znth i current 0) < (Znth p current 0))) ”
  &&  “ (increasing ((@sublist Z) ((i + 1 )) ((i + 1 )) (current)) ) ”
  &&  “ (Permutation input ((@replace_Znth Z) (i) ((Znth i current 0)) (current)) ) ”
  &&  “ ((Znth i current 0) <= 25000) ”
  &&  “ (1 <= (Znth i current 0)) ”
  &&  emp
).

Definition sort_coins_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < i)) /\ (i < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))
.

Definition sort_coins_entail_wit_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  forall (p : Z), (((i < p) /\ (p <= i)) -> ((Znth i current 0) < (Znth p current 0)))
.

Definition sort_coins_entail_wit_2_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (increasing ((@sublist Z) ((i + 1 )) ((i + 1 )) (current)) )
.

Definition sort_coins_entail_wit_2_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (Permutation input ((@replace_Znth Z) (i) ((Znth i current 0)) (current)) )
.

Definition sort_coins_entail_wit_2_split_goal_5 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  ((Znth i current 0) <= 25000)
.

Definition sort_coins_entail_wit_2_split_goal_6 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (1 <= (Znth i current 0))
.

Definition sort_coins_entail_wit_3 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j - 1 )) ”
  &&  “ ((j - 1 ) <= i) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) ((j - 1 )) (x) (current_2)) ) ”
  &&  “ (increasing ((@sublist Z) (0) ((j - 1 )) (current_2)) ) ”
  &&  “ (increasing ((@sublist Z) (((j - 1 ) + 1 )) ((i + 1 )) (current_2)) ) ”
  &&  “ forall (p : Z), ((((j - 1 ) < p) /\ (p <= i)) -> (x < (Znth p current_2 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (j - 1 ))) /\ ((j - 1 ) < q)) /\ (q <= i)) -> ((Znth p current_2 0) <= (Znth q current_2 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current_2 ) ”
  &&  (IntArray.full a n current_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (25000)) ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) ) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (j - 1 ))) /\ ((j - 1 ) < q)) /\ (q <= i)) -> ((Znth p ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) 0) <= (Znth q ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) 0))) ”
  &&  “ forall (p : Z), ((((j - 1 ) < p) /\ (p <= i)) -> (x < (Znth p ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) 0))) ”
  &&  “ (increasing ((@sublist Z) (((j - 1 ) + 1 )) ((i + 1 )) (((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)))) ) ”
  &&  “ (increasing ((@sublist Z) (0) ((j - 1 )) (((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)))) ) ”
  &&  “ (Permutation input ((@replace_Znth Z) ((j - 1 )) (x) (((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)))) ) ”
  &&  emp
).

Definition sort_coins_entail_wit_3_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  ((@Forall Z) (Z.ge (25000)) ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) )
.

Definition sort_coins_entail_wit_3_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) )
.

Definition sort_coins_entail_wit_3_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < (j - 1 ))) /\ ((j - 1 ) < q)) /\ (q <= i)) -> ((Znth p ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) 0) <= (Znth q ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) 0)))
.

Definition sort_coins_entail_wit_3_split_goal_4 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  forall (p : Z), ((((j - 1 ) < p) /\ (p <= i)) -> (x < (Znth p ((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)) 0)))
.

Definition sort_coins_entail_wit_3_split_goal_5 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (increasing ((@sublist Z) (((j - 1 ) + 1 )) ((i + 1 )) (((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)))) )
.

Definition sort_coins_entail_wit_3_split_goal_6 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (increasing ((@sublist Z) (0) ((j - 1 )) (((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)))) )
.

Definition sort_coins_entail_wit_3_split_goal_7 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (Permutation input ((@replace_Znth Z) ((j - 1 )) (x) (((@replace_Znth Z) (j) ((Znth (j - 1 ) current 0)) (current)))) )
.

Definition sort_coins_entail_wit_4_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) (x) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (Permutation input current_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (current_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) current_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current_2 ) ”
  &&  (IntArray.full a n current_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (25000)) ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (j) (x) (current)))) ) ”
  &&  emp
).

Definition sort_coins_entail_wit_4_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  ((@Forall Z) (Z.ge (25000)) ((@replace_Znth Z) (j) (x) (current)) )
.

Definition sort_coins_entail_wit_4_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (j) (x) (current)) )
.

Definition sort_coins_entail_wit_4_1_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  (increasing ((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (j) (x) (current)))) )
.

Definition sort_coins_entail_wit_4_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n ((@replace_Znth Z) (j) (x) (current)) )
|--
  EX (current_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (Permutation input current_2 ) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (current_2)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) current_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current_2 ) ”
  &&  (IntArray.full a n current_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.ge (25000)) ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (j) (x) (current)))) ) ”
  &&  emp
).

Definition sort_coins_entail_wit_4_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  ((@Forall Z) (Z.ge (25000)) ((@replace_Znth Z) (j) (x) (current)) )
.

Definition sort_coins_entail_wit_4_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  ((@Forall Z) (Z.le (1)) ((@replace_Znth Z) (j) (x) (current)) )
.

Definition sort_coins_entail_wit_4_2_split_goal_3 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (increasing ((@sublist Z) (0) ((i + 1 )) (((@replace_Znth Z) (j) (x) (current)))) )
.

Definition sort_coins_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  EX (sorted: (@list Z)) ,
  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ ((@Forall Z) (Z.le (1)) sorted ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) sorted ) ”
  &&  (IntArray.full a n sorted )
) \/
(
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  TT && emp 
|--
  “ (increasing current ) ”
  &&  emp
).

Definition sort_coins_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (increasing current )
.

Definition sort_coins_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i <= n)) (PreH6 : (Permutation input current )) (PreH7 : (increasing ((@sublist Z) (0) (i) (current)) )) (PreH8 : ((@Forall Z) (Z.le (1)) current )) (PreH9 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (Permutation input current ) ”
  &&  “ (increasing ((@sublist Z) (0) (i) (current)) ) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i current 0))
  **  (IntArray.missing_i a i 0 n current )
.

Definition sort_coins_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j > 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (j) (current)) ) ”
  &&  “ (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) ) ”
  &&  “ forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (((a + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) current 0))
  **  (IntArray.missing_i a (j - 1 ) 0 n current )
.

Definition sort_coins_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  “ ((Znth (j - 1 ) current 0) > x) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (j) (current)) ) ”
  &&  “ (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) ) ”
  &&  “ forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (((a + ((j - 1 ) * sizeof(INT)))) # Int  |-> (Znth (j - 1 ) current 0))
  **  (IntArray.missing_i a (j - 1 ) 0 n current )
.

Definition sort_coins_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) > x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  “ ((Znth (j - 1 ) current 0) > x) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (j) (current)) ) ”
  &&  “ (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) ) ”
  &&  “ forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a j 0 n current )
.

Definition sort_coins_partial_solve_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : (j <= 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= i)) (PreH5 : (i < n)) (PreH6 : (0 <= j)) (PreH7 : (j <= i)) (PreH8 : (1 <= x)) (PreH9 : (x <= 25000)) (PreH10 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH11 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH12 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH13 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH14 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH15 : ((@Forall Z) (Z.le (1)) current )) (PreH16 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  “ (j <= 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (j) (current)) ) ”
  &&  “ (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) ) ”
  &&  “ forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a j 0 n current )
.

Definition sort_coins_partial_solve_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (current: (@list Z)) (i: Z) (j: Z) (x: Z)  (PreH1 : ((Znth (j - 1 ) current 0) <= x)) (PreH2 : (j > 0)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= i)) (PreH6 : (i < n)) (PreH7 : (0 <= j)) (PreH8 : (j <= i)) (PreH9 : (1 <= x)) (PreH10 : (x <= 25000)) (PreH11 : (Permutation input ((@replace_Znth Z) (j) (x) (current)) )) (PreH12 : (increasing ((@sublist Z) (0) (j) (current)) )) (PreH13 : (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) )) (PreH14 : forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0)))) (PreH15 : forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0)))) (PreH16 : ((@Forall Z) (Z.le (1)) current )) (PreH17 : ((@Forall Z) (Z.ge (25000)) current )),
  (IntArray.full a n current )
|--
  “ ((Znth (j - 1 ) current 0) <= x) ”
  &&  “ (j > 0) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= i) ”
  &&  “ (1 <= x) ”
  &&  “ (x <= 25000) ”
  &&  “ (Permutation input ((@replace_Znth Z) (j) (x) (current)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (j) (current)) ) ”
  &&  “ (increasing ((@sublist Z) ((j + 1 )) ((i + 1 )) (current)) ) ”
  &&  “ forall (p : Z), (((j < p) /\ (p <= i)) -> (x < (Znth p current 0))) ”
  &&  “ forall (p : Z), forall (q : Z), (((((0 <= p) /\ (p < j)) /\ (j < q)) /\ (q <= i)) -> ((Znth p current 0) <= (Znth q current 0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) current ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) current ) ”
  &&  (((a + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i a j 0 n current )
.

(*----- Function P5020 -----*)

Definition P5020_safety_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : ((@Forall Z) (Z.le (1)) sorted )) (PreH4 : ((@Forall Z) (Z.ge (25000)) sorted )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Z) input )) (PreH8 : ((@Forall Z) (Z.le (1)) input )) (PreH9 : ((@Forall Z) (Z.ge (25000)) input )),
  ((( &( "limit" ) )) # Int  |->_)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  (IntArray.full_shape work 25001 )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition P5020_safety_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : ((@Forall Z) (Z.le (1)) sorted )) (PreH4 : ((@Forall Z) (Z.ge (25000)) sorted )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Z) input )) (PreH8 : ((@Forall Z) (Z.le (1)) input )) (PreH9 : ((@Forall Z) (Z.ge (25000)) input )),
  ((( &( "limit" ) )) # Int  |->_)
  **  (IntArray.full a n sorted )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  (IntArray.full_shape work 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : ((@Forall Z) (Z.le (1)) sorted )) (PreH4 : ((@Forall Z) (Z.ge (25000)) sorted )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Z) input )) (PreH8 : ((@Forall Z) (Z.le (1)) input )) (PreH9 : ((@Forall Z) (Z.ge (25000)) input )),
  ((( &( "s" ) )) # Int  |->_)
  **  (IntArray.full a n sorted )
  **  ((( &( "limit" ) )) # Int  |-> (Znth (n - 1 ) sorted 0))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  (IntArray.full_shape work 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full work 25001 ((@replace_Znth Z) (s) (0) (table)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full a n coins )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition P5020_safety_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full work 25001 ((@replace_Znth Z) (s) (0) (table)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full a n coins )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  (IntArray.full a n coins )
  **  (IntArray.full work 25001 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full a n coins )
  **  (IntArray.full work 25001 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full a n coins )
  **  (IntArray.full work 25001 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_9 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  ((( &( "answer" ) )) # Int  |->_)
  **  (IntArray.full work 25001 ((@replace_Znth Z) (0) (1) (table)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full a n coins )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_10 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  (IntArray.full work 25001 ((@replace_Znth Z) (0) (1) (table)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  (IntArray.full a n coins )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_11 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= limit)) (PreH4 : (limit <= 25000)) (PreH5 : (limit = (Znth (n - 1 ) coins 0))) (PreH6 : (Permutation input coins )) (PreH7 : (increasing coins )) (PreH8 : ((@Forall Z) (Z.le (1)) coins )) (PreH9 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (coin = (Znth i coins 0))) (PreH13 : (1 <= coin)) (PreH14 : (coin <= limit)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH18 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_12 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ ((answer + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + 1 )) ”
.

Definition P5020_safety_wit_13 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_14 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ ((s - coin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s - coin )) ”
.

Definition P5020_safety_wit_15 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P5020_safety_wit_16 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_17 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) ((@replace_Znth Z) (s) (1) (table)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition P5020_safety_wit_18 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) ((@replace_Znth Z) (s) (1) (table)) )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_19 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) = 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ ((s + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (s + 1 )) ”
.

Definition P5020_safety_wit_20 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) = 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) table )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "coin" ) )) # Int  |-> coin)
  **  ((( &( "s" ) )) # Int  |-> s)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_safety_wit_21 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition P5020_safety_wit_22 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "work" ) )) # Ptr  |-> work)
  **  ((( &( "limit" ) )) # Int  |-> limit)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P5020_entail_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : ((@Forall Z) (Z.le (1)) sorted )) (PreH4 : ((@Forall Z) (Z.ge (25000)) sorted )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Z) input )) (PreH8 : ((@Forall Z) (Z.le (1)) input )) (PreH9 : ((@Forall Z) (Z.ge (25000)) input )),
  (IntArray.full a n sorted )
  **  (IntArray.full_shape work 25001 )
|--
  EX (coins: (@list Z))  (table: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= (Znth (n - 1 ) sorted 0)) ”
  &&  “ ((Znth (n - 1 ) sorted 0) <= 25000) ”
  &&  “ ((Znth (n - 1 ) sorted 0) = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((Znth (n - 1 ) sorted 0) + 1 )) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (0) (table)) ) ”
  &&  (IntArray.full a n coins )
  **  (IntArray.full work 25001 table )
) \/
(
forall (input: (@list Z)) (n: Z) (work: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : ((@Forall Z) (Z.le (1)) sorted )) (PreH4 : ((@Forall Z) (Z.ge (25000)) sorted )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Z) input )) (PreH8 : ((@Forall Z) (Z.le (1)) input )) (PreH9 : ((@Forall Z) (Z.ge (25000)) input )),
  (IntArray.full_shape work 25001 )
|--
  EX (table: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= (Znth (n - 1 ) sorted 0)) ”
  &&  “ ((Znth (n - 1 ) sorted 0) <= 25000) ”
  &&  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ ((@Forall Z) (Z.le (1)) sorted ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) sorted ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= ((Znth (n - 1 ) sorted 0) + 1 )) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (0) (table)) ) ”
  &&  (IntArray.full work 25001 table )
).

Definition P5020_entail_wit_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full work 25001 ((@replace_Znth Z) (s) (0) (table)) )
  **  (IntArray.full a n coins )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (limit + 1 )) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((s + 1 )) (table_2)) ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work 25001 table_2 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  TT && emp 
|--
  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((s + 1 )) (((@replace_Znth Z) (s) (0) (table)))) ) ”
  &&  emp
).

Definition P5020_entail_wit_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) ((s + 1 )) (((@replace_Znth Z) (s) (0) (table)))) )
.

Definition P5020_entail_wit_3 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full work 25001 ((@replace_Znth Z) (0) (1) (table)) )
  **  (IntArray.full a n coins )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) (0) (coins_2)) 0 ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (0) (coins_2)) table_2 (limit + 1 ) ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full work 25001 ((@replace_Znth Z) (0) (1) (table)) )
|--
  EX (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) (0) (coins)) 0 ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (0) (coins)) table_2 (limit + 1 ) ) ”
  &&  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
).

Definition P5020_entail_wit_4 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i coins 0) = (Znth i coins_2 0)) ”
  &&  “ (1 <= (Znth i coins 0)) ”
  &&  “ ((Znth i coins 0) <= limit) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins_2)) answer ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (i) (coins_2)) table_2 (limit + 1 ) ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  TT && emp 
|--
  “ ((Znth i coins 0) <= limit) ”
  &&  “ (1 <= (Znth i coins 0)) ”
  &&  emp
).

Definition P5020_entail_wit_4_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  ((Znth i coins 0) <= limit)
.

Definition P5020_entail_wit_4_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (1 <= (Znth i coins 0))
.

Definition P5020_entail_wit_5_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins_2 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= coin) ”
  &&  “ (coin <= (limit + 1 )) ”
  &&  “ (0 <= (answer + 1 )) ”
  &&  “ ((answer + 1 ) <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins_2)) (answer + 1 ) ) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_2)) coin table_2 coin limit ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table coin limit ) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) (answer + 1 ) ) ”
  &&  emp
).

Definition P5020_entail_wit_5_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table coin limit )
.

Definition P5020_entail_wit_5_1_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) = 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) (answer + 1 ) )
.

Definition P5020_entail_wit_5_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins_2 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= coin) ”
  &&  “ (coin <= (limit + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins_2)) answer ) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_2)) coin table_2 coin limit ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table coin limit ) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer ) ”
  &&  emp
).

Definition P5020_entail_wit_5_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table coin limit )
.

Definition P5020_entail_wit_5_2_split_goal_2 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : ((Znth coin table 0) <> 0)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= i)) (PreH18 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH19 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )
.

Definition P5020_entail_wit_6_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) ((@replace_Znth Z) (s) (1) (table)) )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins_2 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (limit + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins_2)) answer ) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_2)) coin table_2 (s + 1 ) limit ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin ((@replace_Znth Z) (s) (1) (table)) (s + 1 ) limit ) ”
  &&  emp
).

Definition P5020_entail_wit_6_1_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin ((@replace_Znth Z) (s) (1) (table)) (s + 1 ) limit )
.

Definition P5020_entail_wit_6_2 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) = 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins_2 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= (s + 1 )) ”
  &&  “ ((s + 1 ) <= (limit + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins_2)) answer ) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins_2)) coin table_2 (s + 1 ) limit ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) = 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  TT && emp 
|--
  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table (s + 1 ) limit ) ”
  &&  emp
).

Definition P5020_entail_wit_6_2_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) = 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table (s + 1 ) limit )
.

Definition P5020_entail_wit_7 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  EX (coins_2: (@list Z))  (table_2: (@list Z)) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins_2 0)) ”
  &&  “ (Permutation input coins_2 ) ”
  &&  “ (increasing coins_2 ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins_2 ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins_2 ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins_2)) answer ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins_2)) table_2 (limit + 1 ) ) ”
  &&  (IntArray.full a n coins_2 )
  **  (IntArray.full work (limit + 1 ) table_2 )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
) \/
(
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  TT && emp 
|--
  “ (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins)) table (limit + 1 ) ) ”
  &&  emp
).

Definition P5020_entail_wit_7_split_goal_1 :=
forall (input: (@list Z)) (n: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (DpReachableTable ((@sublist Z) (0) ((i + 1 )) (coins)) table (limit + 1 ) )
.

Definition P5020_return_wit_1 :=
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (MinimumMoneyTypes input answer ) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape work 25001 )
) \/
(
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (MinimumMoneyTypes input answer ) ”
  &&  (IntArray.full_shape a n )
  **  (IntArray.full_shape work 25001 )
).

Definition P5020_return_wit_1_split_goal_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (MinimumMoneyTypes input answer ) ”
.

Definition P5020_return_wit_1_split_goal_spatial :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  (IntArray.full_shape a n )
  **  (IntArray.full_shape work 25001 )
.

Definition P5020_partial_solve_wit_1 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@NoDup Z) input )) (PreH4 : ((@Forall Z) (Z.le (1)) input )) (PreH5 : ((@Forall Z) (Z.ge (25000)) input )),
  (IntArray.full a n input )
  **  (IntArray.full_shape work 25001 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) input ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@NoDup Z) input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) input ) ”
  &&  (IntArray.full a n input )
  **  (IntArray.full_shape work 25001 )
.

Definition P5020_partial_solve_wit_2 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (sorted: (@list Z))  (PreH1 : (Permutation input sorted )) (PreH2 : (increasing sorted )) (PreH3 : ((@Forall Z) (Z.le (1)) sorted )) (PreH4 : ((@Forall Z) (Z.ge (25000)) sorted )) (PreH5 : (1 <= n)) (PreH6 : (n <= 100)) (PreH7 : ((@NoDup Z) input )) (PreH8 : ((@Forall Z) (Z.le (1)) input )) (PreH9 : ((@Forall Z) (Z.ge (25000)) input )),
  (IntArray.full a n sorted )
  **  (IntArray.full_shape work 25001 )
|--
  “ (Permutation input sorted ) ”
  &&  “ (increasing sorted ) ”
  &&  “ ((@Forall Z) (Z.le (1)) sorted ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) sorted ) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ ((@NoDup Z) input ) ”
  &&  “ ((@Forall Z) (Z.le (1)) input ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) input ) ”
  &&  (((a + ((n - 1 ) * sizeof(INT)))) # Int  |-> (Znth (n - 1 ) sorted 0))
  **  (IntArray.missing_i a (n - 1 ) 0 n sorted )
  **  (IntArray.full_shape work 25001 )
.

Definition P5020_partial_solve_wit_3 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full a n coins )
  **  (IntArray.full work 25001 table )
|--
  “ (s <= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (limit + 1 )) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) ) ”
  &&  (((work + (s * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work s 0 25001 table )
  **  (IntArray.full a n coins )
.

Definition P5020_partial_solve_wit_4 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (s: Z)  (PreH1 : (s > limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= s)) (PreH12 : (s <= (limit + 1 ))) (PreH13 : ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) )),
  (IntArray.full a n coins )
  **  (IntArray.full work 25001 table )
|--
  “ (s > limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= s) ”
  &&  “ (s <= (limit + 1 )) ”
  &&  “ ((@Forall Z) (Z.eq (0)) ((@sublist Z) (0) (s) (table)) ) ”
  &&  (((work + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work 0 0 25001 table )
  **  (IntArray.full a n coins )
.

Definition P5020_partial_solve_wit_5 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i <= n)) (PreH13 : (0 <= answer)) (PreH14 : (answer <= i)) (PreH15 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH16 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i coins 0))
  **  (IntArray.missing_i a i 0 n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
.

Definition P5020_partial_solve_wit_6 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (answer: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (1 <= limit)) (PreH4 : (limit <= 25000)) (PreH5 : (limit = (Znth (n - 1 ) coins 0))) (PreH6 : (Permutation input coins )) (PreH7 : (increasing coins )) (PreH8 : ((@Forall Z) (Z.le (1)) coins )) (PreH9 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (coin = (Znth i coins 0))) (PreH13 : (1 <= coin)) (PreH14 : (coin <= limit)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= i)) (PreH17 : (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer )) (PreH18 : (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= i) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) (i) (coins)) answer ) ”
  &&  “ (DpReachableTable ((@sublist Z) (0) (i) (coins)) table (limit + 1 ) ) ”
  &&  (((work + (coin * sizeof(INT)))) # Int  |-> (Znth coin table 0))
  **  (IntArray.missing_i work coin 0 (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
.

Definition P5020_partial_solve_wit_7 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : (s <= limit)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (1 <= limit)) (PreH5 : (limit <= 25000)) (PreH6 : (limit = (Znth (n - 1 ) coins 0))) (PreH7 : (Permutation input coins )) (PreH8 : (increasing coins )) (PreH9 : ((@Forall Z) (Z.le (1)) coins )) (PreH10 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (coin = (Znth i coins 0))) (PreH14 : (1 <= coin)) (PreH15 : (coin <= limit)) (PreH16 : (coin <= s)) (PreH17 : (s <= (limit + 1 ))) (PreH18 : (0 <= answer)) (PreH19 : (answer <= (i + 1 ))) (PreH20 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH21 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full a n coins )
  **  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ (s <= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= s) ”
  &&  “ (s <= (limit + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer ) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit ) ”
  &&  (((work + ((s - coin ) * sizeof(INT)))) # Int  |-> (Znth (s - coin ) table 0))
  **  (IntArray.missing_i work (s - coin ) 0 (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
.

Definition P5020_partial_solve_wit_8 :=
forall (input: (@list Z)) (a: Z) (n: Z) (work: Z) (coins: (@list Z)) (table: (@list Z)) (limit: Z) (i: Z) (coin: Z) (s: Z) (answer: Z)  (PreH1 : ((Znth (s - coin ) table 0) <> 0)) (PreH2 : (s <= limit)) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (1 <= limit)) (PreH6 : (limit <= 25000)) (PreH7 : (limit = (Znth (n - 1 ) coins 0))) (PreH8 : (Permutation input coins )) (PreH9 : (increasing coins )) (PreH10 : ((@Forall Z) (Z.le (1)) coins )) (PreH11 : ((@Forall Z) (Z.ge (25000)) coins )) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (coin = (Znth i coins 0))) (PreH15 : (1 <= coin)) (PreH16 : (coin <= limit)) (PreH17 : (coin <= s)) (PreH18 : (s <= (limit + 1 ))) (PreH19 : (0 <= answer)) (PreH20 : (answer <= (i + 1 ))) (PreH21 : (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer )) (PreH22 : (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit )),
  (IntArray.full work (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
|--
  “ ((Znth (s - coin ) table 0) <> 0) ”
  &&  “ (s <= limit) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (1 <= limit) ”
  &&  “ (limit <= 25000) ”
  &&  “ (limit = (Znth (n - 1 ) coins 0)) ”
  &&  “ (Permutation input coins ) ”
  &&  “ (increasing coins ) ”
  &&  “ ((@Forall Z) (Z.le (1)) coins ) ”
  &&  “ ((@Forall Z) (Z.ge (25000)) coins ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (coin = (Znth i coins 0)) ”
  &&  “ (1 <= coin) ”
  &&  “ (coin <= limit) ”
  &&  “ (coin <= s) ”
  &&  “ (s <= (limit + 1 )) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= (i + 1 )) ”
  &&  “ (MinimumMoneyTypes ((@sublist Z) (0) ((i + 1 )) (coins)) answer ) ”
  &&  “ (DpCoinInnerProgress ((@sublist Z) (0) (i) (coins)) coin table s limit ) ”
  &&  (((work + (s * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i work s 0 (limit + 1 ) table )
  **  (IntArray.full a n coins )
  **  (IntArray.seg_shape work (limit + 1 ) 25001 )
.

Module Type VC_Correct.


Axiom proof_of_sort_coins_safety_wit_1 : sort_coins_safety_wit_1.
Axiom proof_of_sort_coins_safety_wit_2 : sort_coins_safety_wit_2.
Axiom proof_of_sort_coins_safety_wit_3 : sort_coins_safety_wit_3.
Axiom proof_of_sort_coins_safety_wit_4 : sort_coins_safety_wit_4.
Axiom proof_of_sort_coins_safety_wit_5 : sort_coins_safety_wit_5.
Axiom proof_of_sort_coins_safety_wit_6 : sort_coins_safety_wit_6.
Axiom proof_of_sort_coins_safety_wit_7 : sort_coins_safety_wit_7.
Axiom proof_of_sort_coins_safety_wit_8 : sort_coins_safety_wit_8.
Axiom proof_of_sort_coins_safety_wit_9 : sort_coins_safety_wit_9.
Axiom proof_of_sort_coins_safety_wit_10 : sort_coins_safety_wit_10.
Axiom proof_of_sort_coins_safety_wit_11 : sort_coins_safety_wit_11.
Axiom proof_of_sort_coins_safety_wit_12 : sort_coins_safety_wit_12.
Axiom proof_of_sort_coins_entail_wit_1 : sort_coins_entail_wit_1.
Axiom proof_of_sort_coins_entail_wit_2 : sort_coins_entail_wit_2.
Axiom proof_of_sort_coins_entail_wit_3 : sort_coins_entail_wit_3.
Axiom proof_of_sort_coins_entail_wit_4_1 : sort_coins_entail_wit_4_1.
Axiom proof_of_sort_coins_entail_wit_4_2 : sort_coins_entail_wit_4_2.
Axiom proof_of_sort_coins_return_wit_1 : sort_coins_return_wit_1.
Axiom proof_of_sort_coins_partial_solve_wit_1 : sort_coins_partial_solve_wit_1.
Axiom proof_of_sort_coins_partial_solve_wit_2 : sort_coins_partial_solve_wit_2.
Axiom proof_of_sort_coins_partial_solve_wit_3 : sort_coins_partial_solve_wit_3.
Axiom proof_of_sort_coins_partial_solve_wit_4 : sort_coins_partial_solve_wit_4.
Axiom proof_of_sort_coins_partial_solve_wit_5 : sort_coins_partial_solve_wit_5.
Axiom proof_of_sort_coins_partial_solve_wit_6 : sort_coins_partial_solve_wit_6.
Axiom proof_of_P5020_safety_wit_1 : P5020_safety_wit_1.
Axiom proof_of_P5020_safety_wit_2 : P5020_safety_wit_2.
Axiom proof_of_P5020_safety_wit_3 : P5020_safety_wit_3.
Axiom proof_of_P5020_safety_wit_4 : P5020_safety_wit_4.
Axiom proof_of_P5020_safety_wit_5 : P5020_safety_wit_5.
Axiom proof_of_P5020_safety_wit_6 : P5020_safety_wit_6.
Axiom proof_of_P5020_safety_wit_7 : P5020_safety_wit_7.
Axiom proof_of_P5020_safety_wit_8 : P5020_safety_wit_8.
Axiom proof_of_P5020_safety_wit_9 : P5020_safety_wit_9.
Axiom proof_of_P5020_safety_wit_10 : P5020_safety_wit_10.
Axiom proof_of_P5020_safety_wit_11 : P5020_safety_wit_11.
Axiom proof_of_P5020_safety_wit_12 : P5020_safety_wit_12.
Axiom proof_of_P5020_safety_wit_13 : P5020_safety_wit_13.
Axiom proof_of_P5020_safety_wit_14 : P5020_safety_wit_14.
Axiom proof_of_P5020_safety_wit_15 : P5020_safety_wit_15.
Axiom proof_of_P5020_safety_wit_16 : P5020_safety_wit_16.
Axiom proof_of_P5020_safety_wit_17 : P5020_safety_wit_17.
Axiom proof_of_P5020_safety_wit_18 : P5020_safety_wit_18.
Axiom proof_of_P5020_safety_wit_19 : P5020_safety_wit_19.
Axiom proof_of_P5020_safety_wit_20 : P5020_safety_wit_20.
Axiom proof_of_P5020_safety_wit_21 : P5020_safety_wit_21.
Axiom proof_of_P5020_safety_wit_22 : P5020_safety_wit_22.
Axiom proof_of_P5020_entail_wit_1 : P5020_entail_wit_1.
Axiom proof_of_P5020_entail_wit_2 : P5020_entail_wit_2.
Axiom proof_of_P5020_entail_wit_3 : P5020_entail_wit_3.
Axiom proof_of_P5020_entail_wit_4 : P5020_entail_wit_4.
Axiom proof_of_P5020_entail_wit_5_1 : P5020_entail_wit_5_1.
Axiom proof_of_P5020_entail_wit_5_2 : P5020_entail_wit_5_2.
Axiom proof_of_P5020_entail_wit_6_1 : P5020_entail_wit_6_1.
Axiom proof_of_P5020_entail_wit_6_2 : P5020_entail_wit_6_2.
Axiom proof_of_P5020_entail_wit_7 : P5020_entail_wit_7.
Axiom proof_of_P5020_return_wit_1 : P5020_return_wit_1.
Axiom proof_of_P5020_partial_solve_wit_1 : P5020_partial_solve_wit_1.
Axiom proof_of_P5020_partial_solve_wit_2 : P5020_partial_solve_wit_2.
Axiom proof_of_P5020_partial_solve_wit_3 : P5020_partial_solve_wit_3.
Axiom proof_of_P5020_partial_solve_wit_4 : P5020_partial_solve_wit_4.
Axiom proof_of_P5020_partial_solve_wit_5 : P5020_partial_solve_wit_5.
Axiom proof_of_P5020_partial_solve_wit_6 : P5020_partial_solve_wit_6.
Axiom proof_of_P5020_partial_solve_wit_7 : P5020_partial_solve_wit_7.
Axiom proof_of_P5020_partial_solve_wit_8 : P5020_partial_solve_wit_8.

End VC_Correct.
