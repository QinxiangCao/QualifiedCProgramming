From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1031 Require Import p1031_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2002.P1031 Require Import p1031_c_program_spec.
Import p1031_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2002.P1031.p1031_lib.
Local Open Scope sac_scope.

(*----- Function min_moves -----*)

Definition min_moves_safety_wit_1 :=
forall (cards: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) cards )) (PreH4 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH5 : (Z.divide n (sum (cards)) )),
  ((( &( "total" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n cards )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_moves_safety_wit_2 :=
forall (cards: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) cards )) (PreH4 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH5 : (Z.divide n (sum (cards)) )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "total" ) )) # Int  |-> 0)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full a n cards )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_moves_safety_wit_3 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + (Znth i cards 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + (Znth i cards 0) )) ”
) \/
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + (Znth i cards 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (total + (Znth i cards 0) )) ”
).

Definition min_moves_safety_wit_3_split_goal_1 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((total + (Znth i cards 0) ) <= INT_MAX) ”
.

Definition min_moves_safety_wit_3_split_goal_2 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
|--
  “ ((INT_MIN) <= (total + (Znth i cards 0) )) ”
.

Definition min_moves_safety_wit_4 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + (Znth i cards 0) ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_moves_safety_wit_5 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> (total + (Znth i cards 0) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_moves_safety_wit_6 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((( &( "avg" ) )) # Int  |->_)
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full a n cards )
|--
  “ ((total <> (INT_MIN)) \/ (n <> (-1))) ”
  &&  “ (n <> 0) ”
.

Definition min_moves_safety_wit_7 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((( &( "balance" ) )) # Int  |->_)
  **  ((( &( "avg" ) )) # Int  |-> (total ÷ n ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full a n cards )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_moves_safety_wit_8 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((( &( "moves" ) )) # Int  |->_)
  **  ((( &( "balance" ) )) # Int  |-> 0)
  **  ((( &( "avg" ) )) # Int  |-> (total ÷ n ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full a n cards )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_moves_safety_wit_9 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((( &( "moves" ) )) # Int  |-> 0)
  **  ((( &( "balance" ) )) # Int  |-> 0)
  **  ((( &( "avg" ) )) # Int  |-> (total ÷ n ))
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  (IntArray.full a n cards )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_moves_safety_wit_10 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (0 <= moves)) (PreH6 : (moves <= i)) (PreH7 : (total = (sum (cards)))) (PreH8 : (0 <= total)) (PreH9 : (total <= 1000000)) (PreH10 : (1 <= avg)) (PreH11 : (avg <= 10000)) (PreH12 : ((sum (cards)) = (n * avg ))) (PreH13 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH14 : (((-10000) * i ) <= balance)) (PreH15 : (balance <= (10000 * i ))) (PreH16 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH17 : ((@Forall Z) (Z.le (1)) cards )) (PreH18 : ((@Forall Z) (Z.ge (10000)) cards )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
  **  (IntArray.full a n cards )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition min_moves_safety_wit_11 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : (0 <= i)) (PreH4 : (i <= (n - 1 ))) (PreH5 : (0 <= moves)) (PreH6 : (moves <= i)) (PreH7 : (total = (sum (cards)))) (PreH8 : (0 <= total)) (PreH9 : (total <= 1000000)) (PreH10 : (1 <= avg)) (PreH11 : (avg <= 10000)) (PreH12 : ((sum (cards)) = (n * avg ))) (PreH13 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH14 : (((-10000) * i ) <= balance)) (PreH15 : (balance <= (10000 * i ))) (PreH16 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH17 : ((@Forall Z) (Z.le (1)) cards )) (PreH18 : ((@Forall Z) (Z.ge (10000)) cards )),
  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
  **  (IntArray.full a n cards )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_moves_safety_wit_12 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ (((balance + (Znth i cards 0) ) - avg ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((balance + (Znth i cards 0) ) - avg )) ”
) \/
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ (((balance + (Znth i cards 0) ) - avg ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((balance + (Znth i cards 0) ) - avg )) ”
).

Definition min_moves_safety_wit_12_split_goal_1 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ (((balance + (Znth i cards 0) ) - avg ) <= INT_MAX) ”
.

Definition min_moves_safety_wit_12_split_goal_2 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ ((INT_MIN) <= ((balance + (Znth i cards 0) ) - avg )) ”
.

Definition min_moves_safety_wit_13 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ ((balance + (Znth i cards 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (balance + (Znth i cards 0) )) ”
) \/
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ ((balance + (Znth i cards 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (balance + (Znth i cards 0) )) ”
).

Definition min_moves_safety_wit_13_split_goal_1 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ ((balance + (Znth i cards 0) ) <= INT_MAX) ”
.

Definition min_moves_safety_wit_13_split_goal_2 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> balance)
|--
  “ ((INT_MIN) <= (balance + (Znth i cards 0) )) ”
.

Definition min_moves_safety_wit_14 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition min_moves_safety_wit_15 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ ((moves + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (moves + 1 )) ”
.

Definition min_moves_safety_wit_16 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_moves_safety_wit_17 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> (moves + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_moves_safety_wit_18 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> (moves + 1 ))
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_moves_safety_wit_19 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) = 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition min_moves_safety_wit_20 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) = 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
  **  ((( &( "a" ) )) # Ptr  |-> a)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "moves" ) )) # Int  |-> moves)
  **  ((( &( "total" ) )) # Int  |-> total)
  **  ((( &( "avg" ) )) # Int  |-> avg)
  **  ((( &( "balance" ) )) # Int  |-> ((balance + (Znth i cards 0) ) - avg ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition min_moves_entail_wit_1 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) cards )) (PreH4 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH5 : (Z.divide n (sum (cards)) )),
  (IntArray.full a n cards )
|--
  EX (quotient: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (cards))))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  “ ((sum (cards)) = (n * quotient )) ”
  &&  (IntArray.full a n cards )
) \/
(
forall (cards: (@list Z)) (n: Z)  (PreH1 : (1 <= n)) (PreH2 : (n <= 100)) (PreH3 : ((@Forall Z) (Z.le (1)) cards )) (PreH4 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH5 : (Z.divide n (sum (cards)) )),
  TT && emp 
|--
  EX (quotient: Z) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  “ (0 = (sum (((@sublist Z) (0) (0) (cards))))) ”
  &&  “ ((sum (cards)) = (n * quotient )) ”
  &&  emp
).

Definition min_moves_entail_wit_2 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
|--
  EX (quotient_2: Z) ,
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (0 <= (total + (Znth i cards 0) )) ”
  &&  “ ((total + (Znth i cards 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ ((total + (Znth i cards 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (cards))))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  “ ((sum (cards)) = (n * quotient_2 )) ”
  &&  (IntArray.full a n cards )
) \/
(
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  TT && emp 
|--
  “ ((total + (Znth i cards 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (cards))))) ”
  &&  “ ((total + (Znth i cards 0) ) <= (10000 * (i + 1 ) )) ”
  &&  “ (0 <= (total + (Znth i cards 0) )) ”
  &&  emp
).

Definition min_moves_entail_wit_2_split_goal_1 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((total + (Znth i cards 0) ) = (sum (((@sublist Z) (0) ((i + 1 )) (cards)))))
.

Definition min_moves_entail_wit_2_split_goal_2 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((total + (Znth i cards 0) ) <= (10000 * (i + 1 ) ))
.

Definition min_moves_entail_wit_2_split_goal_3 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (0 <= (total + (Znth i cards 0) ))
.

Definition min_moves_entail_wit_3 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (total = (sum (cards))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 1000000) ”
  &&  “ (1 <= (total ÷ n )) ”
  &&  “ ((total ÷ n ) <= 10000) ”
  &&  “ ((sum (cards)) = (n * (total ÷ n ) )) ”
  &&  “ (0 = ((sum (((@sublist Z) (0) (0) (cards)))) - (0 * (total ÷ n ) ) )) ”
  &&  “ (((-10000) * 0 ) <= 0) ”
  &&  “ (0 <= (10000 * 0 )) ”
  &&  “ (0 = (prefix_imbalance_count (cards) ((total ÷ n )) (0))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  (IntArray.full a n cards )
) \/
(
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  TT && emp 
|--
  “ (0 = (prefix_imbalance_count (cards) ((total ÷ n )) (0))) ”
  &&  “ (0 = ((sum (((@sublist Z) (0) (0) (cards)))) - (0 * (total ÷ n ) ) )) ”
  &&  “ ((n * quotient ) = (n * (total ÷ n ) )) ”
  &&  “ ((total ÷ n ) <= 10000) ”
  &&  “ (1 <= (total ÷ n )) ”
  &&  “ (total = (n * quotient )) ”
  &&  emp
).

Definition min_moves_entail_wit_3_split_goal_1 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (0 = (prefix_imbalance_count (cards) ((total ÷ n )) (0)))
.

Definition min_moves_entail_wit_3_split_goal_2 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (0 = ((sum (((@sublist Z) (0) (0) (cards)))) - (0 * (total ÷ n ) ) ))
.

Definition min_moves_entail_wit_3_split_goal_3 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((n * quotient ) = (n * (total ÷ n ) ))
.

Definition min_moves_entail_wit_3_split_goal_4 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  ((total ÷ n ) <= 10000)
.

Definition min_moves_entail_wit_3_split_goal_5 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (1 <= (total ÷ n ))
.

Definition min_moves_entail_wit_3_split_goal_6 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i >= n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (total = (n * quotient ))
.

Definition min_moves_entail_wit_4_1 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= (moves + 1 )) ”
  &&  “ ((moves + 1 ) <= (i + 1 )) ”
  &&  “ (total = (sum (cards))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 1000000) ”
  &&  “ (1 <= avg) ”
  &&  “ (avg <= 10000) ”
  &&  “ ((sum (cards)) = (n * avg )) ”
  &&  “ (((balance + (Znth i cards 0) ) - avg ) = ((sum (((@sublist Z) (0) ((i + 1 )) (cards)))) - ((i + 1 ) * avg ) )) ”
  &&  “ (((-10000) * (i + 1 ) ) <= ((balance + (Znth i cards 0) ) - avg )) ”
  &&  “ (((balance + (Znth i cards 0) ) - avg ) <= (10000 * (i + 1 ) )) ”
  &&  “ ((moves + 1 ) = (prefix_imbalance_count (cards) (avg) ((i + 1 )))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  (IntArray.full a n cards )
) \/
(
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  TT && emp 
|--
  “ ((moves + 1 ) = (prefix_imbalance_count (cards) (avg) ((i + 1 )))) ”
  &&  “ (((balance + (Znth i cards 0) ) - avg ) <= (10000 * (i + 1 ) )) ”
  &&  “ (((-10000) * (i + 1 ) ) <= ((balance + (Znth i cards 0) ) - avg )) ”
  &&  “ (((balance + (Znth i cards 0) ) - avg ) = ((sum (((@sublist Z) (0) ((i + 1 )) (cards)))) - ((i + 1 ) * avg ) )) ”
  &&  emp
).

Definition min_moves_entail_wit_4_1_split_goal_1 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  ((moves + 1 ) = (prefix_imbalance_count (cards) (avg) ((i + 1 ))))
.

Definition min_moves_entail_wit_4_1_split_goal_2 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (((balance + (Znth i cards 0) ) - avg ) <= (10000 * (i + 1 ) ))
.

Definition min_moves_entail_wit_4_1_split_goal_3 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (((-10000) * (i + 1 ) ) <= ((balance + (Znth i cards 0) ) - avg ))
.

Definition min_moves_entail_wit_4_1_split_goal_4 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) <> 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (((balance + (Znth i cards 0) ) - avg ) = ((sum (((@sublist Z) (0) ((i + 1 )) (cards)))) - ((i + 1 ) * avg ) ))
.

Definition min_moves_entail_wit_4_2 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) = 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
|--
  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (n - 1 )) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= (i + 1 )) ”
  &&  “ (total = (sum (cards))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 1000000) ”
  &&  “ (1 <= avg) ”
  &&  “ (avg <= 10000) ”
  &&  “ ((sum (cards)) = (n * avg )) ”
  &&  “ (((balance + (Znth i cards 0) ) - avg ) = ((sum (((@sublist Z) (0) ((i + 1 )) (cards)))) - ((i + 1 ) * avg ) )) ”
  &&  “ (((-10000) * (i + 1 ) ) <= ((balance + (Znth i cards 0) ) - avg )) ”
  &&  “ (((balance + (Znth i cards 0) ) - avg ) <= (10000 * (i + 1 ) )) ”
  &&  “ (moves = (prefix_imbalance_count (cards) (avg) ((i + 1 )))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  (IntArray.full a n cards )
) \/
(
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) = 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  TT && emp 
|--
  “ (moves = (prefix_imbalance_count (cards) (avg) ((i + 1 )))) ”
  &&  “ (0 = ((sum (((@sublist Z) (0) ((i + 1 )) (cards)))) - ((i + 1 ) * avg ) )) ”
  &&  emp
).

Definition min_moves_entail_wit_4_2_split_goal_1 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) = 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (moves = (prefix_imbalance_count (cards) (avg) ((i + 1 ))))
.

Definition min_moves_entail_wit_4_2_split_goal_2 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (((balance + (Znth i cards 0) ) - avg ) = 0)) (PreH2 : (i < (n - 1 ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 100)) (PreH5 : (0 <= i)) (PreH6 : (i <= (n - 1 ))) (PreH7 : (0 <= moves)) (PreH8 : (moves <= i)) (PreH9 : (total = (sum (cards)))) (PreH10 : (0 <= total)) (PreH11 : (total <= 1000000)) (PreH12 : (1 <= avg)) (PreH13 : (avg <= 10000)) (PreH14 : ((sum (cards)) = (n * avg ))) (PreH15 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH16 : (((-10000) * i ) <= balance)) (PreH17 : (balance <= (10000 * i ))) (PreH18 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH19 : ((@Forall Z) (Z.le (1)) cards )) (PreH20 : ((@Forall Z) (Z.ge (10000)) cards )),
  (0 = ((sum (((@sublist Z) (0) ((i + 1 )) (cards)))) - ((i + 1 ) * avg ) ))
.

Definition min_moves_return_wit_1 :=
(
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
|--
  “ (MinimumCardMoves cards moves ) ”
  &&  (IntArray.full a n cards )
) \/
(
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  TT && emp 
|--
  “ (MinimumCardMoves cards moves ) ”
  &&  emp
).

Definition min_moves_return_wit_1_split_goal_1 :=
forall (cards: (@list Z)) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i >= (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (MinimumCardMoves cards moves )
.

Definition min_moves_partial_solve_wit_1 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (total: Z) (quotient: Z)  (PreH1 : (i < n)) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (0 <= total)) (PreH7 : (total <= (10000 * i ))) (PreH8 : (total = (sum (((@sublist Z) (0) (i) (cards)))))) (PreH9 : ((@Forall Z) (Z.le (1)) cards )) (PreH10 : ((@Forall Z) (Z.ge (10000)) cards )) (PreH11 : ((sum (cards)) = (n * quotient ))),
  (IntArray.full a n cards )
|--
  “ (i < n) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= (10000 * i )) ”
  &&  “ (total = (sum (((@sublist Z) (0) (i) (cards))))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  “ ((sum (cards)) = (n * quotient )) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i cards 0))
  **  (IntArray.missing_i a i 0 n cards )
.

Definition min_moves_partial_solve_wit_2 :=
forall (cards: (@list Z)) (a: Z) (n: Z) (i: Z) (moves: Z) (total: Z) (avg: Z) (balance: Z)  (PreH1 : (i < (n - 1 ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 100)) (PreH4 : (0 <= i)) (PreH5 : (i <= (n - 1 ))) (PreH6 : (0 <= moves)) (PreH7 : (moves <= i)) (PreH8 : (total = (sum (cards)))) (PreH9 : (0 <= total)) (PreH10 : (total <= 1000000)) (PreH11 : (1 <= avg)) (PreH12 : (avg <= 10000)) (PreH13 : ((sum (cards)) = (n * avg ))) (PreH14 : (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) ))) (PreH15 : (((-10000) * i ) <= balance)) (PreH16 : (balance <= (10000 * i ))) (PreH17 : (moves = (prefix_imbalance_count (cards) (avg) (i)))) (PreH18 : ((@Forall Z) (Z.le (1)) cards )) (PreH19 : ((@Forall Z) (Z.ge (10000)) cards )),
  (IntArray.full a n cards )
|--
  “ (i < (n - 1 )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 100) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (n - 1 )) ”
  &&  “ (0 <= moves) ”
  &&  “ (moves <= i) ”
  &&  “ (total = (sum (cards))) ”
  &&  “ (0 <= total) ”
  &&  “ (total <= 1000000) ”
  &&  “ (1 <= avg) ”
  &&  “ (avg <= 10000) ”
  &&  “ ((sum (cards)) = (n * avg )) ”
  &&  “ (balance = ((sum (((@sublist Z) (0) (i) (cards)))) - (i * avg ) )) ”
  &&  “ (((-10000) * i ) <= balance) ”
  &&  “ (balance <= (10000 * i )) ”
  &&  “ (moves = (prefix_imbalance_count (cards) (avg) (i))) ”
  &&  “ ((@Forall Z) (Z.le (1)) cards ) ”
  &&  “ ((@Forall Z) (Z.ge (10000)) cards ) ”
  &&  (((a + (i * sizeof(INT)))) # Int  |-> (Znth i cards 0))
  **  (IntArray.missing_i a i 0 n cards )
.

Module Type VC_Correct.


Axiom proof_of_min_moves_safety_wit_1 : min_moves_safety_wit_1.
Axiom proof_of_min_moves_safety_wit_2 : min_moves_safety_wit_2.
Axiom proof_of_min_moves_safety_wit_3 : min_moves_safety_wit_3.
Axiom proof_of_min_moves_safety_wit_4 : min_moves_safety_wit_4.
Axiom proof_of_min_moves_safety_wit_5 : min_moves_safety_wit_5.
Axiom proof_of_min_moves_safety_wit_6 : min_moves_safety_wit_6.
Axiom proof_of_min_moves_safety_wit_7 : min_moves_safety_wit_7.
Axiom proof_of_min_moves_safety_wit_8 : min_moves_safety_wit_8.
Axiom proof_of_min_moves_safety_wit_9 : min_moves_safety_wit_9.
Axiom proof_of_min_moves_safety_wit_10 : min_moves_safety_wit_10.
Axiom proof_of_min_moves_safety_wit_11 : min_moves_safety_wit_11.
Axiom proof_of_min_moves_safety_wit_12 : min_moves_safety_wit_12.
Axiom proof_of_min_moves_safety_wit_13 : min_moves_safety_wit_13.
Axiom proof_of_min_moves_safety_wit_14 : min_moves_safety_wit_14.
Axiom proof_of_min_moves_safety_wit_15 : min_moves_safety_wit_15.
Axiom proof_of_min_moves_safety_wit_16 : min_moves_safety_wit_16.
Axiom proof_of_min_moves_safety_wit_17 : min_moves_safety_wit_17.
Axiom proof_of_min_moves_safety_wit_18 : min_moves_safety_wit_18.
Axiom proof_of_min_moves_safety_wit_19 : min_moves_safety_wit_19.
Axiom proof_of_min_moves_safety_wit_20 : min_moves_safety_wit_20.
Axiom proof_of_min_moves_entail_wit_1 : min_moves_entail_wit_1.
Axiom proof_of_min_moves_entail_wit_2 : min_moves_entail_wit_2.
Axiom proof_of_min_moves_entail_wit_3 : min_moves_entail_wit_3.
Axiom proof_of_min_moves_entail_wit_4_1 : min_moves_entail_wit_4_1.
Axiom proof_of_min_moves_entail_wit_4_2 : min_moves_entail_wit_4_2.
Axiom proof_of_min_moves_return_wit_1 : min_moves_return_wit_1.
Axiom proof_of_min_moves_partial_solve_wit_1 : min_moves_partial_solve_wit_1.
Axiom proof_of_min_moves_partial_solve_wit_2 : min_moves_partial_solve_wit_2.

End VC_Correct.
