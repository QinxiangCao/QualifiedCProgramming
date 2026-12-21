From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1199 Require Import kingdoms_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2010.P1199 Require Import kingdoms_c_program_spec.
Import kingdoms_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2010.P1199.kingdoms_lib.
Local Open Scope sac_scope.

(*----- Function three_kingdoms -----*)

Definition three_kingdoms_safety_wit_1 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 500)) (PreH3 : (n = (2 * k ))) (PreH4 : (KingdomsMatrix a n )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition three_kingdoms_safety_wit_2 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 500)) (PreH3 : (n = (2 * k ))) (PreH4 : (KingdomsMatrix a n )),
  ((( &( "row" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition three_kingdoms_safety_wit_3 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (row < n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (0 <= row)) (PreH6 : (row <= n)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= 1000000000)) (PreH9 : (KingdomsMatrix a n )) (PreH10 : (KingdomsRowsBest a n row answer )),
  ((( &( "largest" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition three_kingdoms_safety_wit_4 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (row < n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (0 <= row)) (PreH6 : (row <= n)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= 1000000000)) (PreH9 : (KingdomsMatrix a n )) (PreH10 : (KingdomsRowsBest a n row answer )),
  ((( &( "second" ) )) # Int  |->_)
  **  ((( &( "largest" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition three_kingdoms_safety_wit_5 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (row < n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (0 <= row)) (PreH6 : (row <= n)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= 1000000000)) (PreH9 : (KingdomsMatrix a n )) (PreH10 : (KingdomsRowsBest a n row answer )),
  ((( &( "column" ) )) # Int  |->_)
  **  ((( &( "second" ) )) # Int  |-> 0)
  **  ((( &( "largest" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition three_kingdoms_safety_wit_6 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (column <> row)) (PreH2 : (column < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (((row * n ) + column ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((row * n ) + column )) ”
.

Definition three_kingdoms_safety_wit_7 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (column <> row)) (PreH2 : (column < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ ((row * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row * n )) ”
.

Definition three_kingdoms_safety_wit_8 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH2 : (column <> row)) (PreH3 : (column < n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> largest)
  **  ((( &( "largest" ) )) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition three_kingdoms_safety_wit_9 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH2 : (column <> row)) (PreH3 : (column < n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> largest)
  **  ((( &( "largest" ) )) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition three_kingdoms_safety_wit_10 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) > second)) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition three_kingdoms_safety_wit_11 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) > second)) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition three_kingdoms_safety_wit_12 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) <= second)) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition three_kingdoms_safety_wit_13 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) <= second)) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition three_kingdoms_safety_wit_14 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (column = row)) (PreH2 : (column < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ ((column + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (column + 1 )) ”
.

Definition three_kingdoms_safety_wit_15 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (column = row)) (PreH2 : (column < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition three_kingdoms_safety_wit_16 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (second > answer)) (PreH2 : (column >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> second)
  **  (IntArray.full strength (n * n ) a )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition three_kingdoms_safety_wit_17 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (second > answer)) (PreH2 : (column >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> second)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition three_kingdoms_safety_wit_18 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (second <= answer)) (PreH2 : (column >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ ((row + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (row + 1 )) ”
.

Definition three_kingdoms_safety_wit_19 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (second <= answer)) (PreH2 : (column >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition three_kingdoms_entail_wit_1 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z)  (PreH1 : (4 <= n)) (PreH2 : (n <= 500)) (PreH3 : (n = (2 * k ))) (PreH4 : (KingdomsMatrix a n )),
  ((( &( "row" ) )) # Int  |-> 0)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  (IntArray.full strength (n * n ) a )
|--
  EX (k_2: Z)  (row: Z)  (answer: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row) ”
  &&  “ (row <= n) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row answer ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (KingdomsMatrix a n )),
  TT && emp 
|--
  “ (KingdomsRowsBest a (2 * k ) 0 0 ) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (KingdomsMatrix a n )),
  (KingdomsRowsBest a (2 * k ) 0 0 )
.

Definition three_kingdoms_entail_wit_2 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (row < n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (0 <= row)) (PreH6 : (row <= n)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= 1000000000)) (PreH9 : (KingdomsMatrix a n )) (PreH10 : (KingdomsRowsBest a n row answer )),
  ((( &( "column" ) )) # Int  |-> 0)
  **  ((( &( "second" ) )) # Int  |-> 0)
  **  ((( &( "largest" ) )) # Int  |-> 0)
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  EX (k_2: Z)  (row_2: Z)  (column: Z)  (second: Z)  (largest: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 < n) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= n) ”
  &&  “ (0 <= ((row_2 * n ) + column )) ”
  &&  “ ((column < n) -> (((row_2 * n ) + column ) < (n * n ))) ”
  &&  “ (0 <= second) ”
  &&  “ (second <= largest) ”
  &&  “ (largest <= 1000000000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  “ (KingdomsRowTopTwo a n row_2 column largest second ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "column" ) )) # Int  |-> column)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (row < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row <= n)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 1000000000)) (PreH10 : (KingdomsMatrix a n )) (PreH11 : (KingdomsRowsBest a n row answer )),
  TT && emp 
|--
  “ (KingdomsRowTopTwo a (2 * k ) row 0 0 0 ) ”
  &&  “ ((0 < (2 * k )) -> (((row * (2 * k ) ) + 0 ) < ((2 * k ) * (2 * k ) ))) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_2_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (row < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row <= n)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 1000000000)) (PreH10 : (KingdomsMatrix a n )) (PreH11 : (KingdomsRowsBest a n row answer )),
  (KingdomsRowTopTwo a (2 * k ) row 0 0 0 )
.

Definition three_kingdoms_entail_wit_2_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (row < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row <= n)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 1000000000)) (PreH10 : (KingdomsMatrix a n )) (PreH11 : (KingdomsRowsBest a n row answer )),
  ((0 < (2 * k )) -> (((row * (2 * k ) ) + 0 ) < ((2 * k ) * (2 * k ) )))
.

Definition three_kingdoms_entail_wit_3_1 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH2 : (column <> row)) (PreH3 : (column < n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> (column + 1 ))
  **  ((( &( "second" ) )) # Int  |-> largest)
  **  ((( &( "largest" ) )) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  EX (k_2: Z)  (row_2: Z)  (column_2: Z)  (second_2: Z)  (largest_2: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 < n) ”
  &&  “ (0 <= column_2) ”
  &&  “ (column_2 <= n) ”
  &&  “ (0 <= ((row_2 * n ) + column_2 )) ”
  &&  “ ((column_2 < n) -> (((row_2 * n ) + column_2 ) < (n * n ))) ”
  &&  “ (0 <= second_2) ”
  &&  “ (second_2 <= largest_2) ”
  &&  “ (largest_2 <= 1000000000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  “ (KingdomsRowTopTwo a n row_2 column_2 largest_2 second_2 ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "column" ) )) # Int  |-> column_2)
  **  ((( &( "second" ) )) # Int  |-> second_2)
  **  ((( &( "largest" ) )) # Int  |-> largest_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  TT && emp 
|--
  “ (KingdomsRowTopTwo a (2 * k ) row (column + 1 ) (Znth ((row * (2 * k ) ) + column ) a 0) largest ) ”
  &&  “ ((Znth ((row * (2 * k ) ) + column ) a 0) <= 1000000000) ”
  &&  “ (((column + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (column + 1 ) ) < ((2 * k ) * (2 * k ) ))) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_3_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (KingdomsRowTopTwo a (2 * k ) row (column + 1 ) (Znth ((row * (2 * k ) ) + column ) a 0) largest )
.

Definition three_kingdoms_entail_wit_3_1_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  ((Znth ((row * (2 * k ) ) + column ) a 0) <= 1000000000)
.

Definition three_kingdoms_entail_wit_3_1_split_goal_3 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (((column + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (column + 1 ) ) < ((2 * k ) * (2 * k ) )))
.

Definition three_kingdoms_entail_wit_3_2 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) > second)) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> (column + 1 ))
  **  ((( &( "second" ) )) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  EX (k_2: Z)  (row_2: Z)  (column_2: Z)  (second_2: Z)  (largest_2: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 < n) ”
  &&  “ (0 <= column_2) ”
  &&  “ (column_2 <= n) ”
  &&  “ (0 <= ((row_2 * n ) + column_2 )) ”
  &&  “ ((column_2 < n) -> (((row_2 * n ) + column_2 ) < (n * n ))) ”
  &&  “ (0 <= second_2) ”
  &&  “ (second_2 <= largest_2) ”
  &&  “ (largest_2 <= 1000000000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  “ (KingdomsRowTopTwo a n row_2 column_2 largest_2 second_2 ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "column" ) )) # Int  |-> column_2)
  **  ((( &( "second" ) )) # Int  |-> second_2)
  **  ((( &( "largest" ) )) # Int  |-> largest_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > second)) (PreH3 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH4 : (column <> row)) (PreH5 : (column < n)) (PreH6 : (4 <= n)) (PreH7 : (n <= 500)) (PreH8 : (n = (2 * k ))) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= column)) (PreH12 : (column <= n)) (PreH13 : (0 <= ((row * n ) + column ))) (PreH14 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH15 : (0 <= second)) (PreH16 : (second <= largest)) (PreH17 : (largest <= 1000000000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : (KingdomsMatrix a n )) (PreH21 : (KingdomsRowsBest a n row answer )) (PreH22 : (KingdomsRowTopTwo a n row column largest second )),
  TT && emp 
|--
  “ (KingdomsRowTopTwo a (2 * k ) row (column + 1 ) largest (Znth ((row * (2 * k ) ) + column ) a 0) ) ”
  &&  “ (((column + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (column + 1 ) ) < ((2 * k ) * (2 * k ) ))) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_3_2_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > second)) (PreH3 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH4 : (column <> row)) (PreH5 : (column < n)) (PreH6 : (4 <= n)) (PreH7 : (n <= 500)) (PreH8 : (n = (2 * k ))) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= column)) (PreH12 : (column <= n)) (PreH13 : (0 <= ((row * n ) + column ))) (PreH14 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH15 : (0 <= second)) (PreH16 : (second <= largest)) (PreH17 : (largest <= 1000000000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : (KingdomsMatrix a n )) (PreH21 : (KingdomsRowsBest a n row answer )) (PreH22 : (KingdomsRowTopTwo a n row column largest second )),
  (KingdomsRowTopTwo a (2 * k ) row (column + 1 ) largest (Znth ((row * (2 * k ) ) + column ) a 0) )
.

Definition three_kingdoms_entail_wit_3_2_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) > second)) (PreH3 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH4 : (column <> row)) (PreH5 : (column < n)) (PreH6 : (4 <= n)) (PreH7 : (n <= 500)) (PreH8 : (n = (2 * k ))) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= column)) (PreH12 : (column <= n)) (PreH13 : (0 <= ((row * n ) + column ))) (PreH14 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH15 : (0 <= second)) (PreH16 : (second <= largest)) (PreH17 : (largest <= 1000000000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : (KingdomsMatrix a n )) (PreH21 : (KingdomsRowsBest a n row answer )) (PreH22 : (KingdomsRowTopTwo a n row column largest second )),
  (((column + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (column + 1 ) ) < ((2 * k ) * (2 * k ) )))
.

Definition three_kingdoms_entail_wit_3_3 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : ((Znth ((row * n ) + column ) a 0) <= second)) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH3 : (column <> row)) (PreH4 : (column < n)) (PreH5 : (4 <= n)) (PreH6 : (n <= 500)) (PreH7 : (n = (2 * k ))) (PreH8 : (0 <= row)) (PreH9 : (row < n)) (PreH10 : (0 <= column)) (PreH11 : (column <= n)) (PreH12 : (0 <= ((row * n ) + column ))) (PreH13 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH14 : (0 <= second)) (PreH15 : (second <= largest)) (PreH16 : (largest <= 1000000000)) (PreH17 : (0 <= answer)) (PreH18 : (answer <= 1000000000)) (PreH19 : (KingdomsMatrix a n )) (PreH20 : (KingdomsRowsBest a n row answer )) (PreH21 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
  **  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> (column + 1 ))
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
|--
  EX (k_2: Z)  (row_2: Z)  (column_2: Z)  (second_2: Z)  (largest_2: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 < n) ”
  &&  “ (0 <= column_2) ”
  &&  “ (column_2 <= n) ”
  &&  “ (0 <= ((row_2 * n ) + column_2 )) ”
  &&  “ ((column_2 < n) -> (((row_2 * n ) + column_2 ) < (n * n ))) ”
  &&  “ (0 <= second_2) ”
  &&  “ (second_2 <= largest_2) ”
  &&  “ (largest_2 <= 1000000000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  “ (KingdomsRowTopTwo a n row_2 column_2 largest_2 second_2 ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "column" ) )) # Int  |-> column_2)
  **  ((( &( "second" ) )) # Int  |-> second_2)
  **  ((( &( "largest" ) )) # Int  |-> largest_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= second)) (PreH3 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH4 : (column <> row)) (PreH5 : (column < n)) (PreH6 : (4 <= n)) (PreH7 : (n <= 500)) (PreH8 : (n = (2 * k ))) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= column)) (PreH12 : (column <= n)) (PreH13 : (0 <= ((row * n ) + column ))) (PreH14 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH15 : (0 <= second)) (PreH16 : (second <= largest)) (PreH17 : (largest <= 1000000000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : (KingdomsMatrix a n )) (PreH21 : (KingdomsRowsBest a n row answer )) (PreH22 : (KingdomsRowTopTwo a n row column largest second )),
  TT && emp 
|--
  “ (KingdomsRowTopTwo a (2 * k ) row (column + 1 ) largest second ) ”
  &&  “ (((column + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (column + 1 ) ) < ((2 * k ) * (2 * k ) ))) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_3_3_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= second)) (PreH3 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH4 : (column <> row)) (PreH5 : (column < n)) (PreH6 : (4 <= n)) (PreH7 : (n <= 500)) (PreH8 : (n = (2 * k ))) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= column)) (PreH12 : (column <= n)) (PreH13 : (0 <= ((row * n ) + column ))) (PreH14 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH15 : (0 <= second)) (PreH16 : (second <= largest)) (PreH17 : (largest <= 1000000000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : (KingdomsMatrix a n )) (PreH21 : (KingdomsRowsBest a n row answer )) (PreH22 : (KingdomsRowTopTwo a n row column largest second )),
  (KingdomsRowTopTwo a (2 * k ) row (column + 1 ) largest second )
.

Definition three_kingdoms_entail_wit_3_3_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : ((Znth ((row * n ) + column ) a 0) <= second)) (PreH3 : ((Znth ((row * n ) + column ) a 0) <= largest)) (PreH4 : (column <> row)) (PreH5 : (column < n)) (PreH6 : (4 <= n)) (PreH7 : (n <= 500)) (PreH8 : (n = (2 * k ))) (PreH9 : (0 <= row)) (PreH10 : (row < n)) (PreH11 : (0 <= column)) (PreH12 : (column <= n)) (PreH13 : (0 <= ((row * n ) + column ))) (PreH14 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH15 : (0 <= second)) (PreH16 : (second <= largest)) (PreH17 : (largest <= 1000000000)) (PreH18 : (0 <= answer)) (PreH19 : (answer <= 1000000000)) (PreH20 : (KingdomsMatrix a n )) (PreH21 : (KingdomsRowsBest a n row answer )) (PreH22 : (KingdomsRowTopTwo a n row column largest second )),
  (((column + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (column + 1 ) ) < ((2 * k ) * (2 * k ) )))
.

Definition three_kingdoms_entail_wit_3_4 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (column = row)) (PreH2 : (column < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row)
  **  ((( &( "column" ) )) # Int  |-> (column + 1 ))
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "largest" ) )) # Int  |-> largest)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  EX (k_2: Z)  (row_2: Z)  (column_2: Z)  (second_2: Z)  (largest_2: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 < n) ”
  &&  “ (0 <= column_2) ”
  &&  “ (column_2 <= n) ”
  &&  “ (0 <= ((row_2 * n ) + column_2 )) ”
  &&  “ ((column_2 < n) -> (((row_2 * n ) + column_2 ) < (n * n ))) ”
  &&  “ (0 <= second_2) ”
  &&  “ (second_2 <= largest_2) ”
  &&  “ (largest_2 <= 1000000000) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  “ (KingdomsRowTopTwo a n row_2 column_2 largest_2 second_2 ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "column" ) )) # Int  |-> column_2)
  **  ((( &( "second" ) )) # Int  |-> second_2)
  **  ((( &( "largest" ) )) # Int  |-> largest_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (column = row)) (PreH3 : (column < n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  TT && emp 
|--
  “ (KingdomsRowTopTwo a (2 * k ) row (row + 1 ) largest second ) ”
  &&  “ (((row + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (row + 1 ) ) < ((2 * k ) * (2 * k ) ))) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_3_4_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (column = row)) (PreH3 : (column < n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (KingdomsRowTopTwo a (2 * k ) row (row + 1 ) largest second )
.

Definition three_kingdoms_entail_wit_3_4_split_goal_2 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (column = row)) (PreH3 : (column < n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (((row + 1 ) < (2 * k )) -> (((row * (2 * k ) ) + (row + 1 ) ) < ((2 * k ) * (2 * k ) )))
.

Definition three_kingdoms_entail_wit_4_1 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (second > answer)) (PreH2 : (column >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> (row + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> second)
  **  (IntArray.full strength (n * n ) a )
|--
  EX (k_2: Z)  (row_2: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 <= n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (second > answer)) (PreH3 : (column >= n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  TT && emp 
|--
  “ (KingdomsRowsBest a (2 * k ) (row + 1 ) second ) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_4_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (second > answer)) (PreH3 : (column >= n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (KingdomsRowsBest a (2 * k ) (row + 1 ) second )
.

Definition three_kingdoms_entail_wit_4_2 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (second <= answer)) (PreH2 : (column >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> (row + 1 ))
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full strength (n * n ) a )
|--
  EX (k_2: Z)  (row_2: Z)  (answer_2: Z) ,
  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k_2 )) ”
  &&  “ (0 <= row_2) ”
  &&  “ (row_2 <= n) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row_2 answer_2 ) ”
  &&  ((( &( "strength" ) )) # Ptr  |-> strength)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "row" ) )) # Int  |-> row_2)
  **  ((( &( "answer" ) )) # Int  |-> answer_2)
  **  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (second <= answer)) (PreH3 : (column >= n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  TT && emp 
|--
  “ (KingdomsRowsBest a (2 * k ) (row + 1 ) answer ) ”
  &&  emp
).

Definition three_kingdoms_entail_wit_4_2_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (second <= answer)) (PreH3 : (column >= n)) (PreH4 : (4 <= n)) (PreH5 : (n <= 500)) (PreH6 : (n = (2 * k ))) (PreH7 : (0 <= row)) (PreH8 : (row < n)) (PreH9 : (0 <= column)) (PreH10 : (column <= n)) (PreH11 : (0 <= ((row * n ) + column ))) (PreH12 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH13 : (0 <= second)) (PreH14 : (second <= largest)) (PreH15 : (largest <= 1000000000)) (PreH16 : (0 <= answer)) (PreH17 : (answer <= 1000000000)) (PreH18 : (KingdomsMatrix a n )) (PreH19 : (KingdomsRowsBest a n row answer )) (PreH20 : (KingdomsRowTopTwo a n row column largest second )),
  (KingdomsRowsBest a (2 * k ) (row + 1 ) answer )
.

Definition three_kingdoms_return_wit_1 :=
(
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (row >= n)) (PreH2 : (4 <= n)) (PreH3 : (n <= 500)) (PreH4 : (n = (2 * k ))) (PreH5 : (0 <= row)) (PreH6 : (row <= n)) (PreH7 : (0 <= answer)) (PreH8 : (answer <= 1000000000)) (PreH9 : (KingdomsMatrix a n )) (PreH10 : (KingdomsRowsBest a n row answer )),
  (IntArray.full strength (n * n ) a )
|--
  “ (KingdomsSpec a n answer ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  (IntArray.full strength (n * n ) a )
) \/
(
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (row >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row <= n)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 1000000000)) (PreH10 : (KingdomsMatrix a n )) (PreH11 : (KingdomsRowsBest a n row answer )),
  TT && emp 
|--
  “ (KingdomsSpec a (2 * k ) answer ) ”
  &&  emp
).

Definition three_kingdoms_return_wit_1_split_goal_1 :=
forall (a: (@list Z)) (n: Z) (k: Z) (row: Z) (answer: Z)  (PreH1 : (((@Zlength Z) (a)) = (n * n ))) (PreH2 : (row >= n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row <= n)) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 1000000000)) (PreH10 : (KingdomsMatrix a n )) (PreH11 : (KingdomsRowsBest a n row answer )),
  (KingdomsSpec a (2 * k ) answer )
.

Definition three_kingdoms_partial_solve_wit_1 :=
forall (a: (@list Z)) (strength: Z) (n: Z) (k: Z) (row: Z) (column: Z) (second: Z) (largest: Z) (answer: Z)  (PreH1 : (column <> row)) (PreH2 : (column < n)) (PreH3 : (4 <= n)) (PreH4 : (n <= 500)) (PreH5 : (n = (2 * k ))) (PreH6 : (0 <= row)) (PreH7 : (row < n)) (PreH8 : (0 <= column)) (PreH9 : (column <= n)) (PreH10 : (0 <= ((row * n ) + column ))) (PreH11 : ((column < n) -> (((row * n ) + column ) < (n * n )))) (PreH12 : (0 <= second)) (PreH13 : (second <= largest)) (PreH14 : (largest <= 1000000000)) (PreH15 : (0 <= answer)) (PreH16 : (answer <= 1000000000)) (PreH17 : (KingdomsMatrix a n )) (PreH18 : (KingdomsRowsBest a n row answer )) (PreH19 : (KingdomsRowTopTwo a n row column largest second )),
  (IntArray.full strength (n * n ) a )
|--
  “ (column <> row) ”
  &&  “ (column < n) ”
  &&  “ (4 <= n) ”
  &&  “ (n <= 500) ”
  &&  “ (n = (2 * k )) ”
  &&  “ (0 <= row) ”
  &&  “ (row < n) ”
  &&  “ (0 <= column) ”
  &&  “ (column <= n) ”
  &&  “ (0 <= ((row * n ) + column )) ”
  &&  “ ((column < n) -> (((row * n ) + column ) < (n * n ))) ”
  &&  “ (0 <= second) ”
  &&  “ (second <= largest) ”
  &&  “ (largest <= 1000000000) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 1000000000) ”
  &&  “ (KingdomsMatrix a n ) ”
  &&  “ (KingdomsRowsBest a n row answer ) ”
  &&  “ (KingdomsRowTopTwo a n row column largest second ) ”
  &&  (((strength + (((row * n ) + column ) * sizeof(INT)))) # Int  |-> (Znth ((row * n ) + column ) a 0))
  **  (IntArray.missing_i strength ((row * n ) + column ) 0 (n * n ) a )
.

Module Type VC_Correct.


Axiom proof_of_three_kingdoms_safety_wit_1 : three_kingdoms_safety_wit_1.
Axiom proof_of_three_kingdoms_safety_wit_2 : three_kingdoms_safety_wit_2.
Axiom proof_of_three_kingdoms_safety_wit_3 : three_kingdoms_safety_wit_3.
Axiom proof_of_three_kingdoms_safety_wit_4 : three_kingdoms_safety_wit_4.
Axiom proof_of_three_kingdoms_safety_wit_5 : three_kingdoms_safety_wit_5.
Axiom proof_of_three_kingdoms_safety_wit_6 : three_kingdoms_safety_wit_6.
Axiom proof_of_three_kingdoms_safety_wit_7 : three_kingdoms_safety_wit_7.
Axiom proof_of_three_kingdoms_safety_wit_8 : three_kingdoms_safety_wit_8.
Axiom proof_of_three_kingdoms_safety_wit_9 : three_kingdoms_safety_wit_9.
Axiom proof_of_three_kingdoms_safety_wit_10 : three_kingdoms_safety_wit_10.
Axiom proof_of_three_kingdoms_safety_wit_11 : three_kingdoms_safety_wit_11.
Axiom proof_of_three_kingdoms_safety_wit_12 : three_kingdoms_safety_wit_12.
Axiom proof_of_three_kingdoms_safety_wit_13 : three_kingdoms_safety_wit_13.
Axiom proof_of_three_kingdoms_safety_wit_14 : three_kingdoms_safety_wit_14.
Axiom proof_of_three_kingdoms_safety_wit_15 : three_kingdoms_safety_wit_15.
Axiom proof_of_three_kingdoms_safety_wit_16 : three_kingdoms_safety_wit_16.
Axiom proof_of_three_kingdoms_safety_wit_17 : three_kingdoms_safety_wit_17.
Axiom proof_of_three_kingdoms_safety_wit_18 : three_kingdoms_safety_wit_18.
Axiom proof_of_three_kingdoms_safety_wit_19 : three_kingdoms_safety_wit_19.
Axiom proof_of_three_kingdoms_entail_wit_1 : three_kingdoms_entail_wit_1.
Axiom proof_of_three_kingdoms_entail_wit_2 : three_kingdoms_entail_wit_2.
Axiom proof_of_three_kingdoms_entail_wit_3_1 : three_kingdoms_entail_wit_3_1.
Axiom proof_of_three_kingdoms_entail_wit_3_2 : three_kingdoms_entail_wit_3_2.
Axiom proof_of_three_kingdoms_entail_wit_3_3 : three_kingdoms_entail_wit_3_3.
Axiom proof_of_three_kingdoms_entail_wit_3_4 : three_kingdoms_entail_wit_3_4.
Axiom proof_of_three_kingdoms_entail_wit_4_1 : three_kingdoms_entail_wit_4_1.
Axiom proof_of_three_kingdoms_entail_wit_4_2 : three_kingdoms_entail_wit_4_2.
Axiom proof_of_three_kingdoms_return_wit_1 : three_kingdoms_return_wit_1.
Axiom proof_of_three_kingdoms_partial_solve_wit_1 : three_kingdoms_partial_solve_wit_1.

End VC_Correct.
