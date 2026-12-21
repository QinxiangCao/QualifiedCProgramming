From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_c_program.
From SimpleC.Verification Require Import array3_strategy_goal.
From SimpleC.Verification Require Import array3_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2000.P1004 Require Import P1004_c_program_spec.
Import P1004_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2000.P1004.P1004_lib.
Local Open Scope sac_scope.

(*----- Function P1004 -----*)

Definition P1004_safety_wit_1 :=
forall (rows: (@list (@list Z))) (initial: (@list (@list (@list Z)))) (n: Z) (grid: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))),
  ((( &( "step" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 initial )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition P1004_safety_wit_2 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= ((2 * n ) + 1 ))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH6 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition P1004_safety_wit_3 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= ((2 * n ) + 1 ))) (PreH5 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH6 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition P1004_safety_wit_4 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > n)) (PreH2 : (step <= (2 * n ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= ((2 * n ) + 1 ))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH8 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - n )) ”
.

Definition P1004_safety_wit_5 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step <= (2 * n ))) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= ((2 * n ) + 1 ))) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH8 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "lo" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_6 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step > n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> (step - n ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_7 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step <= n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - 1 )) ”
.

Definition P1004_safety_wit_8 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > n)) (PreH2 : (step <= n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_9 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step <= n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "hi" ) )) # Int  |->_)
  **  ((( &( "lo" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_10 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_11 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_12 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_13 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_14 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "first_col" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - first ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - first )) ”
.

Definition P1004_safety_wit_15 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "first_col" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - first ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - first )) ”
.

Definition P1004_safety_wit_16 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_17 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_18 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_19 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ False ”
.

Definition P1004_safety_wit_20 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "second_col" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - second ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - second )) ”
.

Definition P1004_safety_wit_21 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "second_col" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - second ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - second )) ”
.

Definition P1004_safety_wit_22 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1004_safety_wit_23 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |->_)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition P1004_safety_wit_24 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_25 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_26 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first > 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step <= n)) (PreH8 : (lo = 1)) (PreH9 : (step <= n)) (PreH10 : (hi = (step - 1 ))) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_27 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first > 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step > n)) (PreH8 : (lo = (step - n ))) (PreH9 : (step > n)) (PreH10 : (hi = n)) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_28 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((second - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second - 1 )) ”
.

Definition P1004_safety_wit_29 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first - 1 )) ”
.

Definition P1004_safety_wit_30 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - 1 )) ”
.

Definition P1004_safety_wit_31 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_32 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_33 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_34 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((second - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second - 1 )) ”
.

Definition P1004_safety_wit_35 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first - 1 )) ”
.

Definition P1004_safety_wit_36 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - 1 )) ”
.

Definition P1004_safety_wit_37 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_38 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_39 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "best" ) )) # Int  |-> 0)
  **  ((( &( "second_col" ) )) # Int  |-> (step - second ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_40 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_41 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_42 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col > 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first - 1 )) ”
.

Definition P1004_safety_wit_43 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col > 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - 1 )) ”
.

Definition P1004_safety_wit_44 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col > 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_45 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col > 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_46 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_47 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_48 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((second - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second - 1 )) ”
.

Definition P1004_safety_wit_49 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - 1 )) ”
.

Definition P1004_safety_wit_50 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_51 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_52 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_53 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col > 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_54 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step - 1 )) ”
.

Definition P1004_safety_wit_55 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_56 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) )) ”
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) )) ”
).

Definition P1004_safety_wit_56_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition P1004_safety_wit_56_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((INT_MIN) <= (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) )) ”
.

Definition P1004_safety_wit_57 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first_col - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first_col - 1 )) ”
.

Definition P1004_safety_wit_58 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first - 1 )) ”
.

Definition P1004_safety_wit_59 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_60 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> best)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_61 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) )) ”
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) )) ”
).

Definition P1004_safety_wit_61_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition P1004_safety_wit_61_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((INT_MIN) <= ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) )) ”
.

Definition P1004_safety_wit_62 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((second_col - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second_col - 1 )) ”
.

Definition P1004_safety_wit_63 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((second - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second - 1 )) ”
.

Definition P1004_safety_wit_64 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_65 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
  **  ((( &( "second_col" ) )) # Int  |-> second_col)
  **  ((( &( "best" ) )) # Int  |-> (best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ))
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_66 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full (dp + (step * (10 * (10 * sizeof(INT))))) 10 10 ((@replace_Znth (@list Z)) (first) (((@replace_Znth Z) (second) (((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) )) ((Znth first (Znth step table inhabitant) inhabitant)))) ((Znth step table inhabitant))) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
|--
  “ ((second + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second + 1 )) ”
.

Definition P1004_safety_wit_67 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full (dp + (step * (10 * (10 * sizeof(INT))))) 10 10 ((@replace_Znth (@list Z)) (first) (((@replace_Znth Z) (second) (((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) )) ((Znth first (Znth step table inhabitant) inhabitant)))) ((Znth step table inhabitant))) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_68 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first = second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full (dp + (step * (10 * (10 * sizeof(INT))))) 10 10 ((@replace_Znth (@list Z)) (first) (((@replace_Znth Z) (second) ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) )) ((Znth first (Znth step table inhabitant) inhabitant)))) ((Znth step table inhabitant))) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
|--
  “ ((second + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (second + 1 )) ”
.

Definition P1004_safety_wit_69 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first = second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full (dp + (step * (10 * (10 * sizeof(INT))))) 10 10 ((@replace_Znth (@list Z)) (first) (((@replace_Znth Z) (second) ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) )) ((Znth first (Znth step table inhabitant) inhabitant)))) ((Znth step table inhabitant))) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  ((( &( "second" ) )) # Int  |-> second)
  **  ((( &( "first_col" ) )) # Int  |-> first_col)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_70 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first + 1 )) ”
.

Definition P1004_safety_wit_71 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_72 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((first + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (first + 1 )) ”
.

Definition P1004_safety_wit_73 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  ((( &( "lo" ) )) # Int  |-> lo)
  **  ((( &( "hi" ) )) # Int  |-> hi)
  **  ((( &( "first" ) )) # Int  |-> first)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_74 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition P1004_safety_wit_75 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_76 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition P1004_safety_wit_77 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition P1004_safety_wit_78 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= ((2 * n ) + 1 ))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH7 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ ((2 * n ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * n )) ”
.

Definition P1004_safety_wit_79 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= ((2 * n ) + 1 ))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH7 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "grid" ) )) # Ptr  |-> grid)
  **  ((( &( "dp" ) )) # Ptr  |-> dp)
  **  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition P1004_entail_wit_1 :=
(
forall (rows: (@list (@list Z))) (initial: (@list (@list (@list Z)))) (n: Z) (grid: Z) (dp: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 initial )
|--
  EX (table: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= 2) ”
  &&  “ (2 <= ((2 * n ) + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table 2 0 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
) \/
(
forall (rows: (@list (@list Z))) (initial: (@list (@list (@list Z)))) (n: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) initial 2 0 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (initial: (@list (@list (@list Z)))) (n: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))),
  (GridDiagonalProgress n (GridEntries (n) (rows)) initial 2 0 0 )
.

Definition P1004_entail_wit_2_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > n)) (PreH2 : (step > n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step > n) ”
  &&  “ ((step - n ) = (step - n )) ”
  &&  “ (step > n) ”
  &&  “ (n = n) ”
  &&  “ ((step - n ) <= (step - n )) ”
  &&  “ ((step - n ) <= (n + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step (step - n ) 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > n)) (PreH2 : (step > n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step (step - n ) 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_2_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step > n)) (PreH2 : (step > n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table step (step - n ) 0 )
.

Definition P1004_entail_wit_2_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step <= n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step <= n) ”
  &&  “ (1 = 1) ”
  &&  “ (step <= n) ”
  &&  “ ((step - 1 ) = (step - 1 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= ((step - 1 ) + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step 1 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step <= n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step 1 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_2_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) (PreH1 : (step <= n)) (PreH2 : (step <= n)) (PreH3 : (step <= (2 * n ))) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= ((2 * n ) + 1 ))) (PreH8 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH9 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table step 1 0 )
.

Definition P1004_entail_wit_3_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step <= n) ”
  &&  “ (lo = 1) ”
  &&  “ (step <= n) ”
  &&  “ (hi = (step - 1 )) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= lo) ”
  &&  “ (lo <= (hi + 1 )) ”
  &&  “ ((step - first ) = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first lo ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 1 ) ”
  &&  emp
).

Definition P1004_entail_wit_3_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 1 )
.

Definition P1004_entail_wit_3_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step > n) ”
  &&  “ (lo = (step - n )) ”
  &&  “ (step > n) ”
  &&  “ (hi = n) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= lo) ”
  &&  “ (lo <= (hi + 1 )) ”
  &&  “ ((step - first ) = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first lo ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first (step - n ) ) ”
  &&  emp
).

Definition P1004_entail_wit_3_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table step first (step - n ) )
.

Definition P1004_entail_wit_4_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ ((step - second ) = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= (step - second )) ”
  &&  “ ((step - second ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  “ (n = (Z.min (n) ((step - 1 )))) ”
  &&  “ ((step - n ) = (Z.max (1) ((step - n )))) ”
  &&  emp
).

Definition P1004_entail_wit_4_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))
.

Definition P1004_entail_wit_4_1_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (n = (Z.min (n) ((step - 1 ))))
.

Definition P1004_entail_wit_4_1_split_goal_3 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((step - n ) = (Z.max (1) ((step - n ))))
.

Definition P1004_entail_wit_4_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ ((step - second ) = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= (step - second )) ”
  &&  “ ((step - second ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  “ ((step - 1 ) = (Z.min (n) ((step - 1 )))) ”
  &&  “ (1 = (Z.max (1) ((step - n )))) ”
  &&  emp
).

Definition P1004_entail_wit_4_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))
.

Definition P1004_entail_wit_4_2_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((step - 1 ) = (Z.min (n) ((step - 1 ))))
.

Definition P1004_entail_wit_4_2_split_goal_3 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (1 = (Z.max (1) ((step - n ))))
.

Definition P1004_entail_wit_4_3 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step <= n)) (PreH8 : (lo = 1)) (PreH9 : (step <= n)) (PreH10 : (hi = (step - 1 ))) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ ((step - second ) = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= (step - second )) ”
  &&  “ ((step - second ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (0 = (GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step <= n)) (PreH8 : (lo = 1)) (PreH9 : (step <= n)) (PreH10 : (hi = (step - 1 ))) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  “ ((step - 1 ) = (Z.min (n) ((step - 1 )))) ”
  &&  “ (1 = (Z.max (1) ((step - n )))) ”
  &&  emp
).

Definition P1004_entail_wit_4_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step <= n)) (PreH8 : (lo = 1)) (PreH9 : (step <= n)) (PreH10 : (hi = (step - 1 ))) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))
.

Definition P1004_entail_wit_4_3_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step <= n)) (PreH8 : (lo = 1)) (PreH9 : (step <= n)) (PreH10 : (hi = (step - 1 ))) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((step - 1 ) = (Z.min (n) ((step - 1 ))))
.

Definition P1004_entail_wit_4_3_split_goal_3 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step <= n)) (PreH8 : (lo = 1)) (PreH9 : (step <= n)) (PreH10 : (hi = (step - 1 ))) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (1 = (Z.max (1) ((step - n ))))
.

Definition P1004_entail_wit_4_4 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step > n)) (PreH8 : (lo = (step - n ))) (PreH9 : (step > n)) (PreH10 : (hi = n)) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ ((step - second ) = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= (step - second )) ”
  &&  “ ((step - second ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (0 = (GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step > n)) (PreH8 : (lo = (step - n ))) (PreH9 : (step > n)) (PreH10 : (hi = n)) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  “ (n = (Z.min (n) ((step - 1 )))) ”
  &&  “ ((step - n ) = (Z.max (1) ((step - n )))) ”
  &&  emp
).

Definition P1004_entail_wit_4_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step > n)) (PreH8 : (lo = (step - n ))) (PreH9 : (step > n)) (PreH10 : (hi = n)) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))
.

Definition P1004_entail_wit_4_4_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step > n)) (PreH8 : (lo = (step - n ))) (PreH9 : (step > n)) (PreH10 : (hi = n)) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (n = (Z.min (n) ((step - 1 ))))
.

Definition P1004_entail_wit_4_4_split_goal_3 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (second <= hi)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (step > n)) (PreH8 : (lo = (step - n ))) (PreH9 : (step > n)) (PreH10 : (hi = n)) (PreH11 : (lo <= first)) (PreH12 : (first <= hi)) (PreH13 : (lo <= second)) (PreH14 : (second <= (hi + 1 ))) (PreH15 : (first_col = (step - first ))) (PreH16 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH17 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((step - n ) = (Z.max (1) ((step - n ))))
.

Definition P1004_entail_wit_4_5 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ ((step - second ) = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= (step - second )) ”
  &&  “ ((step - second ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (0 = (GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  “ (n = (Z.min (n) ((step - 1 )))) ”
  &&  “ ((step - n ) = (Z.max (1) ((step - n )))) ”
  &&  emp
).

Definition P1004_entail_wit_4_5_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))
.

Definition P1004_entail_wit_4_5_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (n = (Z.min (n) ((step - 1 ))))
.

Definition P1004_entail_wit_4_5_split_goal_3 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((step - n ) = (Z.max (1) ((step - n ))))
.

Definition P1004_entail_wit_4_6 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ ((step - second ) = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= (step - second )) ”
  &&  “ ((step - second ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (0 = (GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  “ ((step - 1 ) = (Z.min (n) ((step - 1 )))) ”
  &&  “ (1 = (Z.max (1) ((step - n )))) ”
  &&  emp
).

Definition P1004_entail_wit_4_6_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (0 = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))
.

Definition P1004_entail_wit_4_6_split_goal_2 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  ((step - 1 ) = (Z.min (n) ((step - 1 ))))
.

Definition P1004_entail_wit_4_6_split_goal_3 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (1 = (Z.max (1) ((step - n ))))
.

Definition P1004_entail_wit_5_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second_col > 1)) (PreH3 : (first > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second_col > 1)) (PreH3 : (first > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  TT && emp 
|--
  “ (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_5_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second_col > 1)) (PreH3 : (first > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))
.

Definition P1004_entail_wit_5_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second_col > 1)) (PreH3 : (first > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second_col > 1)) (PreH3 : (first > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_5_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second_col > 1)) (PreH3 : (first > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))
.

Definition P1004_entail_wit_5_3 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_5_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))
.

Definition P1004_entail_wit_5_4 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col <= 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col <= 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_5_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col <= 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))
.

Definition P1004_entail_wit_6_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  TT && emp 
|--
  “ (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  emp
).

Definition P1004_entail_wit_6_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))
.

Definition P1004_entail_wit_6_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  emp
).

Definition P1004_entail_wit_6_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))
.

Definition P1004_entail_wit_6_3 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  emp
).

Definition P1004_entail_wit_6_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))
.

Definition P1004_entail_wit_6_4 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  emp
).

Definition P1004_entail_wit_6_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second <= 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))
.

Definition P1004_entail_wit_7_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second_col > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second_col > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  TT && emp 
|--
  “ (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_7_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) > best)) (PreH2 : (second_col > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))
.

Definition P1004_entail_wit_7_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second_col > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second_col > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_7_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)) <= best)) (PreH2 : (second_col > 1)) (PreH3 : (first_col > 1)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (lo = (Z.max (1) ((step - n ))))) (PreH9 : (hi = (Z.min (n) ((step - 1 ))))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= hi)) (PreH14 : (first_col = (step - first ))) (PreH15 : (second_col = (step - second ))) (PreH16 : (1 <= first)) (PreH17 : (first <= n)) (PreH18 : (1 <= second)) (PreH19 : (second <= n)) (PreH20 : (1 <= first_col)) (PreH21 : (first_col <= n)) (PreH22 : (1 <= second_col)) (PreH23 : (second_col <= n)) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH25 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH26 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))
.

Definition P1004_entail_wit_7_3 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_7_3_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first_col <= 1)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))
.

Definition P1004_entail_wit_7_4 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col <= 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table_2) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table_2) ((step - 1 )) (first) (second))))) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col <= 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  TT && emp 
|--
  “ (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  emp
).

Definition P1004_entail_wit_7_4_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (second_col <= 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (best = (Z.max (best) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))
.

Definition P1004_entail_wit_8_1 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full (dp + (step * (10 * (10 * sizeof(INT))))) 10 10 ((@replace_Znth (@list Z)) (first) (((@replace_Znth Z) (second) (((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) ) + ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)) )) ((Znth first (Znth step table inhabitant) inhabitant)))) ((Znth step table inhabitant))) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  (EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step > n) ”
  &&  “ (lo = (step - n )) ”
  &&  “ (step > n) ”
  &&  “ (hi = n) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= (second + 1 )) ”
  &&  “ ((second + 1 ) <= (hi + 1 )) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first (second + 1 ) ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 ))
  ||
  (EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step <= n) ”
  &&  “ (lo = 1) ”
  &&  “ (step <= n) ”
  &&  “ (hi = (step - 1 )) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= (second + 1 )) ”
  &&  “ ((second + 1 ) <= (hi + 1 )) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first (second + 1 ) ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 ))
.

Definition P1004_entail_wit_8_2 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first = second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full (dp + (step * (10 * (10 * sizeof(INT))))) 10 10 ((@replace_Znth (@list Z)) (first) (((@replace_Znth Z) (second) ((best + ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)) )) ((Znth first (Znth step table inhabitant) inhabitant)))) ((Znth step table inhabitant))) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  (EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step > n) ”
  &&  “ (lo = (step - n )) ”
  &&  “ (step > n) ”
  &&  “ (hi = n) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= (second + 1 )) ”
  &&  “ ((second + 1 ) <= (hi + 1 )) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first (second + 1 ) ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 ))
  ||
  (EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step <= n) ”
  &&  “ (lo = 1) ”
  &&  “ (step <= n) ”
  &&  “ (hi = (step - 1 )) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= (second + 1 )) ”
  &&  “ ((second + 1 ) <= (hi + 1 )) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step first (second + 1 ) ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 ))
.

Definition P1004_entail_wit_9_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step > n) ”
  &&  “ (lo = (step - n )) ”
  &&  “ (step > n) ”
  &&  “ (hi = n) ”
  &&  “ (lo <= (first + 1 )) ”
  &&  “ ((first + 1 ) <= (hi + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step (first + 1 ) 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step (first + 1 ) 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_9_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table step (first + 1 ) 0 )
.

Definition P1004_entail_wit_9_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step <= n) ”
  &&  “ (lo = 1) ”
  &&  “ (step <= n) ”
  &&  “ (hi = (step - 1 )) ”
  &&  “ (lo <= (first + 1 )) ”
  &&  “ ((first + 1 ) <= (hi + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 step (first + 1 ) 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step (first + 1 ) 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_9_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) (PreH1 : (second > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= hi)) (PreH12 : (lo <= second)) (PreH13 : (second <= (hi + 1 ))) (PreH14 : (first_col = (step - first ))) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH16 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table step (first + 1 ) 0 )
.

Definition P1004_entail_wit_10_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= ((2 * n ) + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 (step + 1 ) 0 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table (step + 1 ) 0 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_10_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step <= n)) (PreH7 : (lo = 1)) (PreH8 : (step <= n)) (PreH9 : (hi = (step - 1 ))) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table (step + 1 ) 0 0 )
.

Definition P1004_entail_wit_10_2 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= ((2 * n ) + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table_2 (step + 1 ) 0 0 ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  TT && emp 
|--
  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table (step + 1 ) 0 0 ) ”
  &&  emp
).

Definition P1004_entail_wit_10_2_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z)  `(Inhabited (@list Z)) (PreH1 : (first > hi)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (step > n)) (PreH7 : (lo = (step - n ))) (PreH8 : (step > n)) (PreH9 : (hi = n)) (PreH10 : (lo <= first)) (PreH11 : (first <= (hi + 1 ))) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH13 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first 0 )),
  (GridDiagonalProgress n (GridEntries (n) (rows)) table (step + 1 ) 0 0 )
.

Definition P1004_return_wit_1 :=
(
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (step > (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= ((2 * n ) + 1 ))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH7 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
|--
  EX (table_2: (@list (@list (@list Z)))) ,
  “ (TwoPathMaximum n (GridEntries (n) (rows)) n n n n ((@Znth Z) (n) ((Znth n (Znth (2 * n ) table inhabitant) inhabitant)) (0)) ) ”
  &&  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table_2 )
) \/
(
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (step > (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= ((2 * n ) + 1 ))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH7 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  TT && emp 
|--
  “ (TwoPathMaximum n (GridEntries (n) (rows)) n n n n ((@Znth Z) (n) ((Znth n (Znth (2 * n ) table inhabitant) inhabitant)) (0)) ) ”
  &&  emp
).

Definition P1004_return_wit_1_split_goal_1 :=
forall (rows: (@list (@list Z))) (n: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (step > (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= ((2 * n ) + 1 ))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH7 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (TwoPathMaximum n (GridEntries (n) (rows)) n n n n ((@Znth Z) (n) ((Znth n (Znth (2 * n ) table inhabitant) inhabitant)) (0)) )
.

Definition P1004_partial_solve_wit_1 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step > n)) (PreH9 : (lo = (step - n ))) (PreH10 : (step > n)) (PreH11 : (hi = n)) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (second > 1) ”
  &&  “ (first > 1) ”
  &&  “ (second <= hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step > n) ”
  &&  “ (lo = (step - n )) ”
  &&  “ (step > n) ”
  &&  “ (hi = n) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= (hi + 1 )) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  (((((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + ((first - 1 ) * (10 * sizeof(INT)))) + ((second - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + ((first - 1 ) * (10 * sizeof(INT)))) (second - 1 ) 0 10 (Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) (first - 1 ) 0 10 10 (Znth (step - 1 ) table inhabitant) )
  **  (IntArray3.missing_i dp (step - 1 ) 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_2 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first > 1)) (PreH3 : (second <= hi)) (PreH4 : (1 <= n)) (PreH5 : (n <= 9)) (PreH6 : (2 <= step)) (PreH7 : (step <= (2 * n ))) (PreH8 : (step <= n)) (PreH9 : (lo = 1)) (PreH10 : (step <= n)) (PreH11 : (hi = (step - 1 ))) (PreH12 : (lo <= first)) (PreH13 : (first <= hi)) (PreH14 : (lo <= second)) (PreH15 : (second <= (hi + 1 ))) (PreH16 : (first_col = (step - first ))) (PreH17 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH18 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (second > 1) ”
  &&  “ (first > 1) ”
  &&  “ (second <= hi) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (step <= n) ”
  &&  “ (lo = 1) ”
  &&  “ (step <= n) ”
  &&  “ (hi = (step - 1 )) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= (hi + 1 )) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  (((((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + ((first - 1 ) * (10 * sizeof(INT)))) + ((second - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((second - 1 )) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + ((first - 1 ) * (10 * sizeof(INT)))) (second - 1 ) 0 10 (Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) (first - 1 ) 0 10 10 (Znth (step - 1 ) table inhabitant) )
  **  (IntArray3.missing_i dp (step - 1 ) 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_3 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second_col > 1)) (PreH2 : (first > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 ))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (second_col > 1) ”
  &&  “ (first > 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ”
  &&  (((((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + ((first - 1 ) * (10 * sizeof(INT)))) + (second * sizeof(INT)))) # Int  |-> ((@Znth Z) (second) ((Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + ((first - 1 ) * (10 * sizeof(INT)))) second 0 10 (Znth (first - 1 ) (Znth (step - 1 ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) (first - 1 ) 0 10 10 (Znth (step - 1 ) table inhabitant) )
  **  (IntArray3.missing_i dp (step - 1 ) 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_4 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (second > 1) ”
  &&  “ (first_col > 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ”
  &&  (((((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) + ((second - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((second - 1 )) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) (second - 1 ) 0 10 (Znth first (Znth (step - 1 ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) first 0 10 10 (Znth (step - 1 ) table inhabitant) )
  **  (IntArray3.missing_i dp (step - 1 ) 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_5 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (second_col > 1)) (PreH2 : (first_col > 1)) (PreH3 : (1 <= n)) (PreH4 : (n <= 9)) (PreH5 : (2 <= step)) (PreH6 : (step <= (2 * n ))) (PreH7 : (lo = (Z.max (1) ((step - n ))))) (PreH8 : (hi = (Z.min (n) ((step - 1 ))))) (PreH9 : (lo <= first)) (PreH10 : (first <= hi)) (PreH11 : (lo <= second)) (PreH12 : (second <= hi)) (PreH13 : (first_col = (step - first ))) (PreH14 : (second_col = (step - second ))) (PreH15 : (1 <= first)) (PreH16 : (first <= n)) (PreH17 : (1 <= second)) (PreH18 : (second <= n)) (PreH19 : (1 <= first_col)) (PreH20 : (first_col <= n)) (PreH21 : (1 <= second_col)) (PreH22 : (second_col <= n)) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH24 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH25 : (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 ))))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (second_col > 1) ”
  &&  “ (first_col > 1) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ”
  &&  (((((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) + (second * sizeof(INT)))) # Int  |-> ((@Znth Z) (second) ((Znth first (Znth (step - 1 ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) second 0 10 (Znth first (Znth (step - 1 ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + ((step - 1 ) * (10 * (10 * sizeof(INT))))) first 0 10 10 (Znth (step - 1 ) table inhabitant) )
  **  (IntArray3.missing_i dp (step - 1 ) 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_6 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (1 <= n)) (PreH2 : (n <= 9)) (PreH3 : (2 <= step)) (PreH4 : (step <= (2 * n ))) (PreH5 : (lo = (Z.max (1) ((step - n ))))) (PreH6 : (hi = (Z.min (n) ((step - 1 ))))) (PreH7 : (lo <= first)) (PreH8 : (first <= hi)) (PreH9 : (lo <= second)) (PreH10 : (second <= hi)) (PreH11 : (first_col = (step - first ))) (PreH12 : (second_col = (step - second ))) (PreH13 : (1 <= first)) (PreH14 : (first <= n)) (PreH15 : (1 <= second)) (PreH16 : (second <= n)) (PreH17 : (1 <= first_col)) (PreH18 : (first_col <= n)) (PreH19 : (1 <= second_col)) (PreH20 : (second_col <= n)) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH22 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH23 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  ((((grid + ((first - 1 ) * (9 * sizeof(INT)))) + ((first_col - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((first_col - 1 )) ((Znth (first - 1 ) rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((first - 1 ) * (9 * sizeof(INT)))) (first_col - 1 ) 0 9 (Znth (first - 1 ) rows inhabitant) )
  **  (IntArray2.missing_i grid (first - 1 ) 0 n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
.

Definition P1004_partial_solve_wit_7 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (first <> second) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  ((((grid + ((second - 1 ) * (9 * sizeof(INT)))) + ((second_col - 1 ) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((second_col - 1 )) ((Znth (second - 1 ) rows inhabitant)) (0)))
  **  (IntArray.missing_i (grid + ((second - 1 ) * (9 * sizeof(INT)))) (second_col - 1 ) 0 9 (Znth (second - 1 ) rows inhabitant) )
  **  (IntArray2.missing_i grid (second - 1 ) 0 n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
.

Definition P1004_partial_solve_wit_8 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first <> second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (first <> second) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  (((((dp + (step * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) + (second * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ((dp + (step * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) second 0 10 (Znth first (Znth step table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + (step * (10 * (10 * sizeof(INT))))) first 0 10 10 (Znth step table inhabitant) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_9 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z) (lo: Z) (hi: Z) (first: Z) (second: Z) (first_col: Z) (second_col: Z) (best: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (first = second)) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= (2 * n ))) (PreH6 : (lo = (Z.max (1) ((step - n ))))) (PreH7 : (hi = (Z.min (n) ((step - 1 ))))) (PreH8 : (lo <= first)) (PreH9 : (first <= hi)) (PreH10 : (lo <= second)) (PreH11 : (second <= hi)) (PreH12 : (first_col = (step - first ))) (PreH13 : (second_col = (step - second ))) (PreH14 : (1 <= first)) (PreH15 : (first <= n)) (PreH16 : (1 <= second)) (PreH17 : (second <= n)) (PreH18 : (1 <= first_col)) (PreH19 : (first_col <= n)) (PreH20 : (1 <= second_col)) (PreH21 : (second_col <= n)) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH23 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second )) (PreH24 : (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second)))))),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (first = second) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= (2 * n )) ”
  &&  “ (lo = (Z.max (1) ((step - n )))) ”
  &&  “ (hi = (Z.min (n) ((step - 1 )))) ”
  &&  “ (lo <= first) ”
  &&  “ (first <= hi) ”
  &&  “ (lo <= second) ”
  &&  “ (second <= hi) ”
  &&  “ (first_col = (step - first )) ”
  &&  “ (second_col = (step - second )) ”
  &&  “ (1 <= first) ”
  &&  “ (first <= n) ”
  &&  “ (1 <= second) ”
  &&  “ (second <= n) ”
  &&  “ (1 <= first_col) ”
  &&  “ (first_col <= n) ”
  &&  “ (1 <= second_col) ”
  &&  “ (second_col <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step first second ) ”
  &&  “ (best = (Z.max ((Z.max ((Z.max ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) ((second - 1 )))) ((GridPreviousValue (table) ((step - 1 )) ((first - 1 )) (second))))) ((GridPreviousValue (table) ((step - 1 )) (first) ((second - 1 )))))) ((GridPreviousValue (table) ((step - 1 )) (first) (second))))) ”
  &&  (((((dp + (step * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) + (second * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i ((dp + (step * (10 * (10 * sizeof(INT))))) + (first * (10 * sizeof(INT)))) second 0 10 (Znth first (Znth step table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + (step * (10 * (10 * sizeof(INT))))) first 0 10 10 (Znth step table inhabitant) )
  **  (IntArray3.missing_i dp step 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Definition P1004_partial_solve_wit_10 :=
forall (rows: (@list (@list Z))) (n: Z) (grid: Z) (dp: Z) (table: (@list (@list (@list Z)))) (step: Z)  `(Inhabited (@list Z)) `(Inhabited (@list (@list Z))) (PreH1 : (step > (2 * n ))) (PreH2 : (1 <= n)) (PreH3 : (n <= 9)) (PreH4 : (2 <= step)) (PreH5 : (step <= ((2 * n ) + 1 ))) (PreH6 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30)))) (PreH7 : (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 )),
  (IntArray2.full grid n 9 rows )
  **  (IntArray3.full dp ((2 * n ) + 1 ) 10 10 table )
|--
  “ (step > (2 * n )) ”
  &&  “ (1 <= n) ”
  &&  “ (n <= 9) ”
  &&  “ (2 <= step) ”
  &&  “ (step <= ((2 * n ) + 1 )) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < n)) /\ (0 <= c)) /\ (c < n)) -> ((0 <= (Znth c (Znth r rows inhabitant) 0)) /\ ((Znth c (Znth r rows inhabitant) 0) <= 30))) ”
  &&  “ (GridDiagonalProgress n (GridEntries (n) (rows)) table step 0 0 ) ”
  &&  (((((dp + ((2 * n ) * (10 * (10 * sizeof(INT))))) + (n * (10 * sizeof(INT)))) + (n * sizeof(INT)))) # Int  |-> ((@Znth Z) (n) ((Znth n (Znth (2 * n ) table inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((dp + ((2 * n ) * (10 * (10 * sizeof(INT))))) + (n * (10 * sizeof(INT)))) n 0 10 (Znth n (Znth (2 * n ) table inhabitant) inhabitant) )
  **  (IntArray2.missing_i (dp + ((2 * n ) * (10 * (10 * sizeof(INT))))) n 0 10 10 (Znth (2 * n ) table inhabitant) )
  **  (IntArray3.missing_i dp (2 * n ) 0 ((2 * n ) + 1 ) 10 10 table )
  **  (IntArray2.full grid n 9 rows )
.

Module Type VC_Correct.

Include array3_Strategy_Correct.
Include array2_Strategy_Correct.

Axiom proof_of_P1004_safety_wit_1 : P1004_safety_wit_1.
Axiom proof_of_P1004_safety_wit_2 : P1004_safety_wit_2.
Axiom proof_of_P1004_safety_wit_3 : P1004_safety_wit_3.
Axiom proof_of_P1004_safety_wit_4 : P1004_safety_wit_4.
Axiom proof_of_P1004_safety_wit_5 : P1004_safety_wit_5.
Axiom proof_of_P1004_safety_wit_6 : P1004_safety_wit_6.
Axiom proof_of_P1004_safety_wit_7 : P1004_safety_wit_7.
Axiom proof_of_P1004_safety_wit_8 : P1004_safety_wit_8.
Axiom proof_of_P1004_safety_wit_9 : P1004_safety_wit_9.
Axiom proof_of_P1004_safety_wit_10 : P1004_safety_wit_10.
Axiom proof_of_P1004_safety_wit_11 : P1004_safety_wit_11.
Axiom proof_of_P1004_safety_wit_12 : P1004_safety_wit_12.
Axiom proof_of_P1004_safety_wit_13 : P1004_safety_wit_13.
Axiom proof_of_P1004_safety_wit_14 : P1004_safety_wit_14.
Axiom proof_of_P1004_safety_wit_15 : P1004_safety_wit_15.
Axiom proof_of_P1004_safety_wit_16 : P1004_safety_wit_16.
Axiom proof_of_P1004_safety_wit_17 : P1004_safety_wit_17.
Axiom proof_of_P1004_safety_wit_18 : P1004_safety_wit_18.
Axiom proof_of_P1004_safety_wit_19 : P1004_safety_wit_19.
Axiom proof_of_P1004_safety_wit_20 : P1004_safety_wit_20.
Axiom proof_of_P1004_safety_wit_21 : P1004_safety_wit_21.
Axiom proof_of_P1004_safety_wit_22 : P1004_safety_wit_22.
Axiom proof_of_P1004_safety_wit_23 : P1004_safety_wit_23.
Axiom proof_of_P1004_safety_wit_24 : P1004_safety_wit_24.
Axiom proof_of_P1004_safety_wit_25 : P1004_safety_wit_25.
Axiom proof_of_P1004_safety_wit_26 : P1004_safety_wit_26.
Axiom proof_of_P1004_safety_wit_27 : P1004_safety_wit_27.
Axiom proof_of_P1004_safety_wit_28 : P1004_safety_wit_28.
Axiom proof_of_P1004_safety_wit_29 : P1004_safety_wit_29.
Axiom proof_of_P1004_safety_wit_30 : P1004_safety_wit_30.
Axiom proof_of_P1004_safety_wit_31 : P1004_safety_wit_31.
Axiom proof_of_P1004_safety_wit_32 : P1004_safety_wit_32.
Axiom proof_of_P1004_safety_wit_33 : P1004_safety_wit_33.
Axiom proof_of_P1004_safety_wit_34 : P1004_safety_wit_34.
Axiom proof_of_P1004_safety_wit_35 : P1004_safety_wit_35.
Axiom proof_of_P1004_safety_wit_36 : P1004_safety_wit_36.
Axiom proof_of_P1004_safety_wit_37 : P1004_safety_wit_37.
Axiom proof_of_P1004_safety_wit_38 : P1004_safety_wit_38.
Axiom proof_of_P1004_safety_wit_39 : P1004_safety_wit_39.
Axiom proof_of_P1004_safety_wit_40 : P1004_safety_wit_40.
Axiom proof_of_P1004_safety_wit_41 : P1004_safety_wit_41.
Axiom proof_of_P1004_safety_wit_42 : P1004_safety_wit_42.
Axiom proof_of_P1004_safety_wit_43 : P1004_safety_wit_43.
Axiom proof_of_P1004_safety_wit_44 : P1004_safety_wit_44.
Axiom proof_of_P1004_safety_wit_45 : P1004_safety_wit_45.
Axiom proof_of_P1004_safety_wit_46 : P1004_safety_wit_46.
Axiom proof_of_P1004_safety_wit_47 : P1004_safety_wit_47.
Axiom proof_of_P1004_safety_wit_48 : P1004_safety_wit_48.
Axiom proof_of_P1004_safety_wit_49 : P1004_safety_wit_49.
Axiom proof_of_P1004_safety_wit_50 : P1004_safety_wit_50.
Axiom proof_of_P1004_safety_wit_51 : P1004_safety_wit_51.
Axiom proof_of_P1004_safety_wit_52 : P1004_safety_wit_52.
Axiom proof_of_P1004_safety_wit_53 : P1004_safety_wit_53.
Axiom proof_of_P1004_safety_wit_54 : P1004_safety_wit_54.
Axiom proof_of_P1004_safety_wit_55 : P1004_safety_wit_55.
Axiom proof_of_P1004_safety_wit_56 : P1004_safety_wit_56.
Axiom proof_of_P1004_safety_wit_57 : P1004_safety_wit_57.
Axiom proof_of_P1004_safety_wit_58 : P1004_safety_wit_58.
Axiom proof_of_P1004_safety_wit_59 : P1004_safety_wit_59.
Axiom proof_of_P1004_safety_wit_60 : P1004_safety_wit_60.
Axiom proof_of_P1004_safety_wit_61 : P1004_safety_wit_61.
Axiom proof_of_P1004_safety_wit_62 : P1004_safety_wit_62.
Axiom proof_of_P1004_safety_wit_63 : P1004_safety_wit_63.
Axiom proof_of_P1004_safety_wit_64 : P1004_safety_wit_64.
Axiom proof_of_P1004_safety_wit_65 : P1004_safety_wit_65.
Axiom proof_of_P1004_safety_wit_66 : P1004_safety_wit_66.
Axiom proof_of_P1004_safety_wit_67 : P1004_safety_wit_67.
Axiom proof_of_P1004_safety_wit_68 : P1004_safety_wit_68.
Axiom proof_of_P1004_safety_wit_69 : P1004_safety_wit_69.
Axiom proof_of_P1004_safety_wit_70 : P1004_safety_wit_70.
Axiom proof_of_P1004_safety_wit_71 : P1004_safety_wit_71.
Axiom proof_of_P1004_safety_wit_72 : P1004_safety_wit_72.
Axiom proof_of_P1004_safety_wit_73 : P1004_safety_wit_73.
Axiom proof_of_P1004_safety_wit_74 : P1004_safety_wit_74.
Axiom proof_of_P1004_safety_wit_75 : P1004_safety_wit_75.
Axiom proof_of_P1004_safety_wit_76 : P1004_safety_wit_76.
Axiom proof_of_P1004_safety_wit_77 : P1004_safety_wit_77.
Axiom proof_of_P1004_safety_wit_78 : P1004_safety_wit_78.
Axiom proof_of_P1004_safety_wit_79 : P1004_safety_wit_79.
Axiom proof_of_P1004_entail_wit_1 : P1004_entail_wit_1.
Axiom proof_of_P1004_entail_wit_2_1 : P1004_entail_wit_2_1.
Axiom proof_of_P1004_entail_wit_2_2 : P1004_entail_wit_2_2.
Axiom proof_of_P1004_entail_wit_3_1 : P1004_entail_wit_3_1.
Axiom proof_of_P1004_entail_wit_3_2 : P1004_entail_wit_3_2.
Axiom proof_of_P1004_entail_wit_4_1 : P1004_entail_wit_4_1.
Axiom proof_of_P1004_entail_wit_4_2 : P1004_entail_wit_4_2.
Axiom proof_of_P1004_entail_wit_4_3 : P1004_entail_wit_4_3.
Axiom proof_of_P1004_entail_wit_4_4 : P1004_entail_wit_4_4.
Axiom proof_of_P1004_entail_wit_4_5 : P1004_entail_wit_4_5.
Axiom proof_of_P1004_entail_wit_4_6 : P1004_entail_wit_4_6.
Axiom proof_of_P1004_entail_wit_5_1 : P1004_entail_wit_5_1.
Axiom proof_of_P1004_entail_wit_5_2 : P1004_entail_wit_5_2.
Axiom proof_of_P1004_entail_wit_5_3 : P1004_entail_wit_5_3.
Axiom proof_of_P1004_entail_wit_5_4 : P1004_entail_wit_5_4.
Axiom proof_of_P1004_entail_wit_6_1 : P1004_entail_wit_6_1.
Axiom proof_of_P1004_entail_wit_6_2 : P1004_entail_wit_6_2.
Axiom proof_of_P1004_entail_wit_6_3 : P1004_entail_wit_6_3.
Axiom proof_of_P1004_entail_wit_6_4 : P1004_entail_wit_6_4.
Axiom proof_of_P1004_entail_wit_7_1 : P1004_entail_wit_7_1.
Axiom proof_of_P1004_entail_wit_7_2 : P1004_entail_wit_7_2.
Axiom proof_of_P1004_entail_wit_7_3 : P1004_entail_wit_7_3.
Axiom proof_of_P1004_entail_wit_7_4 : P1004_entail_wit_7_4.
Axiom proof_of_P1004_entail_wit_8_1 : P1004_entail_wit_8_1.
Axiom proof_of_P1004_entail_wit_8_2 : P1004_entail_wit_8_2.
Axiom proof_of_P1004_entail_wit_9_1 : P1004_entail_wit_9_1.
Axiom proof_of_P1004_entail_wit_9_2 : P1004_entail_wit_9_2.
Axiom proof_of_P1004_entail_wit_10_1 : P1004_entail_wit_10_1.
Axiom proof_of_P1004_entail_wit_10_2 : P1004_entail_wit_10_2.
Axiom proof_of_P1004_return_wit_1 : P1004_return_wit_1.
Axiom proof_of_P1004_partial_solve_wit_1 : P1004_partial_solve_wit_1.
Axiom proof_of_P1004_partial_solve_wit_2 : P1004_partial_solve_wit_2.
Axiom proof_of_P1004_partial_solve_wit_3 : P1004_partial_solve_wit_3.
Axiom proof_of_P1004_partial_solve_wit_4 : P1004_partial_solve_wit_4.
Axiom proof_of_P1004_partial_solve_wit_5 : P1004_partial_solve_wit_5.
Axiom proof_of_P1004_partial_solve_wit_6 : P1004_partial_solve_wit_6.
Axiom proof_of_P1004_partial_solve_wit_7 : P1004_partial_solve_wit_7.
Axiom proof_of_P1004_partial_solve_wit_8 : P1004_partial_solve_wit_8.
Axiom proof_of_P1004_partial_solve_wit_9 : P1004_partial_solve_wit_9.
Axiom proof_of_P1004_partial_solve_wit_10 : P1004_partial_solve_wit_10.

End VC_Correct.
