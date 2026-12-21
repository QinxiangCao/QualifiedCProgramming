From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import p1311_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import int_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import int_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import uint_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import uint_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import array_shape_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import array_shape_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2011.P1311 Require Import p1311_c_program_spec.
Import p1311_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2011.P1311.p1311_lib.
Local Open Scope sac_scope.

(*----- Function hotel_pairs -----*)

Definition hotel_pairs_safety_wit_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (old_total: (@list Z)) (old_bad: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z)  (PreH1 : (p1311_pre colors prices n k p )),
  ((( &( "init_idx" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k old_total )
  **  (IntArray.full bad k old_bad )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_3 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full total k ((@replace_Znth Z) (init_idx) (0) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_4 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full bad k ((@replace_Znth Z) (init_idx) (0) (suffix)) )
  **  (IntArray.full total k ((@replace_Znth Z) (init_idx) (0) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((init_idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (init_idx + 1 )) ”
.

Definition hotel_pairs_safety_wit_5 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full bad k ((@replace_Znth Z) (init_idx) (0) (suffix)) )
  **  (IntArray.full total k ((@replace_Znth Z) (init_idx) (0) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_6 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_7 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition hotel_pairs_safety_wit_8 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  ((( &( "last" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_9 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "last" ) )) # Int  |-> (-1))
  **  ((( &( "i" ) )) # Int  |-> 0)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_10 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  ((( &( "reset_idx" ) )) # Int  |->_)
  **  (IntArray.full price n prices )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full color n colors )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_11 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "reset_idx" ) )) # Int  |-> reset_idx)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "answer" ) )) # Int64  |-> answer_2)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition hotel_pairs_safety_wit_12 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (IntArray.full bad k ((@replace_Znth Z) (reset_idx) (0) (suffix_3)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "reset_idx" ) )) # Int  |-> reset_idx)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "answer" ) )) # Int64  |-> answer_2)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
|--
  “ ((reset_idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (reset_idx + 1 )) ”
.

Definition hotel_pairs_safety_wit_13 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (IntArray.full bad k ((@replace_Znth Z) (reset_idx) (0) (suffix_3)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i_2)
  **  ((( &( "reset_idx" ) )) # Int  |-> reset_idx)
  **  ((( &( "last" ) )) # Int  |-> last_2)
  **  ((( &( "answer" ) )) # Int64  |-> answer_2)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_14 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
).

Definition hotel_pairs_safety_wit_14_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= INT64_MAX) ”
.

Definition hotel_pairs_safety_wit_14_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((INT64_MIN) <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
.

Definition hotel_pairs_safety_wit_15 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) - (Znth c suffix 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) - (Znth c suffix 0) )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) - (Znth c suffix 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) - (Znth c suffix 0) )) ”
).

Definition hotel_pairs_safety_wit_15_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) - (Znth c suffix 0) ) <= INT_MAX) ”
.

Definition hotel_pairs_safety_wit_15_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((INT_MIN) <= ((Znth c totals 0) - (Znth c suffix 0) )) ”
.

Definition hotel_pairs_safety_wit_16 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
).

Definition hotel_pairs_safety_wit_16_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= INT64_MAX) ”
.

Definition hotel_pairs_safety_wit_16_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((INT64_MIN) <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
.

Definition hotel_pairs_safety_wit_17 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) - (Znth c suffix 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) - (Znth c suffix 0) )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) - (Znth c suffix 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) - (Znth c suffix 0) )) ”
).

Definition hotel_pairs_safety_wit_17_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) - (Znth c suffix 0) ) <= INT_MAX) ”
.

Definition hotel_pairs_safety_wit_17_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((INT_MIN) <= ((Znth c totals 0) - (Znth c suffix 0) )) ”
.

Definition hotel_pairs_safety_wit_18 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) + 1 )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) + 1 )) ”
).

Definition hotel_pairs_safety_wit_18_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) + 1 ) <= INT_MAX) ”
.

Definition hotel_pairs_safety_wit_18_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((INT_MIN) <= ((Znth c totals 0) + 1 )) ”
.

Definition hotel_pairs_safety_wit_19 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_20 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) + 1 )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c totals 0) + 1 )) ”
).

Definition hotel_pairs_safety_wit_20_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (((Znth c totals 0) + 1 ) <= INT_MAX) ”
.

Definition hotel_pairs_safety_wit_20_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ ((INT_MIN) <= ((Znth c totals 0) + 1 )) ”
.

Definition hotel_pairs_safety_wit_21 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_22 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (((Znth c suffix 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c suffix 0) + 1 )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (((Znth c suffix 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c suffix 0) + 1 )) ”
).

Definition hotel_pairs_safety_wit_22_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (((Znth c suffix 0) + 1 ) <= INT_MAX) ”
.

Definition hotel_pairs_safety_wit_22_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ ((INT_MIN) <= ((Znth c suffix 0) + 1 )) ”
.

Definition hotel_pairs_safety_wit_23 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_24 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (((Znth c suffix 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c suffix 0) + 1 )) ”
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (((Znth c suffix 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth c suffix 0) + 1 )) ”
).

Definition hotel_pairs_safety_wit_24_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (((Znth c suffix 0) + 1 ) <= INT_MAX) ”
.

Definition hotel_pairs_safety_wit_24_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ ((INT_MIN) <= ((Znth c suffix 0) + 1 )) ”
.

Definition hotel_pairs_safety_wit_25 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_26 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k ((@replace_Znth Z) (c) (((Znth c suffix 0) + 1 )) (suffix)) )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition hotel_pairs_safety_wit_27 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k ((@replace_Znth Z) (c) (((Znth c suffix 0) + 1 )) (suffix)) )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_28 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k ((@replace_Znth Z) (c) (((Znth c suffix 0) + 1 )) (suffix)) )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition hotel_pairs_safety_wit_29 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k ((@replace_Znth Z) (c) (((Znth c suffix 0) + 1 )) (suffix)) )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_30 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition hotel_pairs_safety_wit_31 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_safety_wit_32 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition hotel_pairs_safety_wit_33 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "p" ) )) # Int  |-> p)
  **  ((( &( "color" ) )) # Ptr  |-> color)
  **  ((( &( "price" ) )) # Ptr  |-> price)
  **  ((( &( "total" ) )) # Ptr  |-> total)
  **  ((( &( "bad" ) )) # Ptr  |-> bad)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "c" ) )) # Int  |-> c)
  **  ((( &( "last" ) )) # Int  |-> last)
  **  ((( &( "answer" ) )) # Int64  |-> (answer + ((Znth c totals 0) - (Znth c suffix 0) ) ))
  **  ((( &( "init_idx" ) )) # Int  |-> init_idx)
  **  (IntArray.full color n colors )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition hotel_pairs_entail_wit_1 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (old_total: (@list Z)) (old_bad: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z)  (PreH1 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k old_total )
  **  (IntArray.full bad k old_bad )
|--
  EX (totals: (@list Z))  (suffix: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ (p1311_zero totals suffix 0 ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (old_total: (@list Z)) (old_bad: (@list Z)) (n: Z) (k: Z) (p: Z)  (PreH1 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (p1311_zero old_total old_bad 0 ) ”
  &&  “ (0 <= k) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_1_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (old_total: (@list Z)) (old_bad: (@list Z)) (n: Z) (k: Z) (p: Z)  (PreH1 : (p1311_pre colors prices n k p )),
  (p1311_zero old_total old_bad 0 )
.

Definition hotel_pairs_entail_wit_1_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z)  (PreH1 : (p1311_pre colors prices n k p )),
  (0 <= k)
.

Definition hotel_pairs_entail_wit_2 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full bad k ((@replace_Znth Z) (init_idx) (0) (suffix)) )
  **  (IntArray.full total k ((@replace_Znth Z) (init_idx) (0) (totals)) )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  EX (totals_2: (@list Z))  (suffix_2: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= (init_idx + 1 )) ”
  &&  “ ((init_idx + 1 ) <= k) ”
  &&  “ (p1311_zero totals_2 suffix_2 (init_idx + 1 ) ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (p1311_zero ((@replace_Znth Z) (init_idx) (0) (totals)) ((@replace_Znth Z) (init_idx) (0) (suffix)) (init_idx + 1 ) ) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_2_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (p1311_zero ((@replace_Znth Z) (init_idx) (0) (totals)) ((@replace_Znth Z) (init_idx) (0) (suffix)) (init_idx + 1 ) )
.

Definition hotel_pairs_entail_wit_3 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  EX (totals_2: (@list Z))  (suffix_2: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (p1311_last prices p 0 (-1) ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k 0 (-1) ) ”
  &&  “ (0 = (p1311_pairs (colors) (prices) (p) (0))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (0 = (p1311_pairs (colors) (prices) (p) (0))) ”
  &&  “ (p1311_tables colors totals suffix k 0 (-1) ) ”
  &&  “ (p1311_last prices p 0 (-1) ) ”
  &&  “ (0 <= n) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_3_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (0 = (p1311_pairs (colors) (prices) (p) (0)))
.

Definition hotel_pairs_entail_wit_3_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (p1311_tables colors totals suffix k 0 (-1) )
.

Definition hotel_pairs_entail_wit_3_split_goal_3 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (p1311_last prices p 0 (-1) )
.

Definition hotel_pairs_entail_wit_3_split_goal_4 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (0 <= n)
.

Definition hotel_pairs_entail_wit_4 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  (IntArray.full price n prices )
  **  (IntArray.full color n colors )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
|--
  EX (totals_3: (@list Z))  (suffix_3: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_reset colors totals_3 suffix_3 k i 0 ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ ((Znth i prices 0) <= p) ”
  &&  “ (i < n) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (p1311_reset colors totals_2 suffix_2 k i 0 ) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_4_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  (p1311_reset colors totals_2 suffix_2 k i 0 )
.

Definition hotel_pairs_entail_wit_4_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  ((p1311_get (i) (prices)) <= p)
.

Definition hotel_pairs_entail_wit_5 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (IntArray.full bad k ((@replace_Znth Z) (reset_idx) (0) (suffix_3)) )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
|--
  EX (totals_4: (@list Z))  (suffix_4: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= (reset_idx + 1 )) ”
  &&  “ ((reset_idx + 1 ) <= k) ”
  &&  “ ((p1311_get (i_2) (prices)) <= p) ”
  &&  “ (p1311_last prices p i_2 last_2 ) ”
  &&  “ (p1311_reset colors totals_4 suffix_4 k i_2 (reset_idx + 1 ) ) ”
  &&  “ (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2))) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 19999900000) ”
  &&  “ ((Znth i prices 0) <= p) ”
  &&  “ (i < n) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_4 )
  **  (IntArray.full bad k suffix_4 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (p1311_reset colors totals_3 ((@replace_Znth Z) (reset_idx) (0) (suffix_3)) k i_2 (reset_idx + 1 ) ) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_5_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (p1311_reset colors totals_3 ((@replace_Znth Z) (reset_idx) (0) (suffix_3)) k i_2 (reset_idx + 1 ) )
.

Definition hotel_pairs_entail_wit_6_1 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
|--
  EX (totals_4: (@list Z))  (suffix_4: (@list Z))  (init_totals: (@list Z))  (init_bad: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ ((Znth i_2 colors 0) = (p1311_get (i_2) (colors))) ”
  &&  “ (0 <= (Znth i_2 colors 0)) ”
  &&  “ ((Znth i_2 colors 0) < k) ”
  &&  “ ((p1311_get (i_2) (prices)) <= p) ”
  &&  “ (i_2 = i_2) ”
  &&  “ (p1311_reset colors totals_4 suffix_4 k i_2 k ) ”
  &&  “ (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2))) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals_4)) = k) ”
  &&  “ (((@Zlength Z) (suffix_4)) = k) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_4 )
  **  (IntArray.full bad k suffix_4 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (((@Zlength Z) (suffix_3)) = k) ”
  &&  “ (((@Zlength Z) (totals_3)) = k) ”
  &&  “ (p1311_reset colors totals_3 suffix_3 k i_2 k ) ”
  &&  “ ((Znth i_2 colors 0) < k) ”
  &&  “ (0 <= (Znth i_2 colors 0)) ”
  &&  “ ((Znth i_2 colors 0) = (p1311_get (i_2) (colors))) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_6_1_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (((@Zlength Z) (suffix_3)) = k)
.

Definition hotel_pairs_entail_wit_6_1_split_goal_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (((@Zlength Z) (totals_3)) = k)
.

Definition hotel_pairs_entail_wit_6_1_split_goal_3 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (p1311_reset colors totals_3 suffix_3 k i_2 k )
.

Definition hotel_pairs_entail_wit_6_1_split_goal_4 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  ((Znth i_2 colors 0) < k)
.

Definition hotel_pairs_entail_wit_6_1_split_goal_5 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (0 <= (Znth i_2 colors 0))
.

Definition hotel_pairs_entail_wit_6_1_split_goal_6 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  ((Znth i_2 colors 0) = (p1311_get (i_2) (colors)))
.

Definition hotel_pairs_entail_wit_6_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
|--
  (EX (totals_3: (@list Z))  (suffix_3: (@list Z))  (init_totals: (@list Z))  (init_bad: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i colors 0) = (p1311_get (i) (colors))) ”
  &&  “ (0 <= (Znth i colors 0)) ”
  &&  “ ((Znth i colors 0) < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_3 suffix_3 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals_3)) = k) ”
  &&  “ (((@Zlength Z) (suffix_3)) = k) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 ))
  ||
  (EX (totals_3: (@list Z))  (suffix_3: (@list Z))  (init_totals: (@list Z))  (init_bad: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ ((Znth i colors 0) = (p1311_get (i) (colors))) ”
  &&  “ (0 <= (Znth i colors 0)) ”
  &&  “ ((Znth i colors 0) < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals_3 suffix_3 k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals_3)) = k) ”
  &&  “ (((@Zlength Z) (suffix_3)) = k) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 ))
.

Definition hotel_pairs_entail_wit_7_1 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k ((@replace_Znth Z) (c) (((Znth c suffix 0) + 1 )) (suffix)) )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
|--
  EX (totals_2: (@list Z))  (suffix_2: (@list Z))  (totals_3: (@list Z))  (suffix_3: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) last ) ”
  &&  “ (p1311_tables colors totals_3 suffix_3 k (i + 1 ) last ) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals_2 suffix_2 init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  TT && emp 
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) last ) ”
  &&  “ (p1311_tables colors ((@replace_Znth Z) ((p1311_get (i) (colors))) (((Znth (p1311_get (i) (colors)) totals 0) + 1 )) (totals)) ((@replace_Znth Z) ((p1311_get (i) (colors))) (((Znth (p1311_get (i) (colors)) suffix 0) + 1 )) (suffix)) ((@Zlength Z) (totals)) (i + 1 ) last ) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= ((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) )) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) <= 19999900000) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_7_2 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k ((@replace_Znth Z) (c) (((Znth c suffix 0) + 1 )) (suffix)) )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
|--
  EX (totals_2: (@list Z))  (suffix_2: (@list Z))  (totals_3: (@list Z))  (suffix_3: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) last ) ”
  &&  “ (p1311_tables colors totals_3 suffix_3 k (i + 1 ) last ) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals_2 suffix_2 init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  TT && emp 
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) i ) ”
  &&  “ (p1311_tables colors ((@replace_Znth Z) ((p1311_get (i) (colors))) (((Znth (p1311_get (i) (colors)) totals 0) + 1 )) (totals)) ((@replace_Znth Z) ((p1311_get (i) (colors))) (((Znth (p1311_get (i) (colors)) suffix 0) + 1 )) (suffix)) ((@Zlength Z) (totals)) (i + 1 ) i ) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= ((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) )) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) <= 19999900000) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_7_3 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
|--
  EX (totals_2: (@list Z))  (suffix_2: (@list Z))  (totals_3: (@list Z))  (suffix_3: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) last ) ”
  &&  “ (p1311_tables colors totals_3 suffix_3 k (i + 1 ) last ) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals_2 suffix_2 init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  TT && emp 
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) last ) ”
  &&  “ (p1311_tables colors ((@replace_Znth Z) ((p1311_get (i) (colors))) (((Znth (p1311_get (i) (colors)) totals 0) + 1 )) (totals)) suffix ((@Zlength Z) (totals)) (i + 1 ) last ) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= ((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) )) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) <= 19999900000) ”
  &&  emp
).

Definition hotel_pairs_entail_wit_7_4 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
|--
  EX (totals_2: (@list Z))  (suffix_2: (@list Z))  (totals_3: (@list Z))  (suffix_3: (@list Z)) ,
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) last ) ”
  &&  “ (p1311_tables colors totals_3 suffix_3 k (i + 1 ) last ) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= (answer + ((Znth c totals 0) - (Znth c suffix 0) ) )) ”
  &&  “ ((answer + ((Znth c totals 0) - (Znth c suffix 0) ) ) <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals_2 suffix_2 init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) <= p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  TT && emp 
|--
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ (p1311_last prices p (i + 1 ) i ) ”
  &&  “ (p1311_tables colors ((@replace_Znth Z) ((p1311_get (i) (colors))) (((Znth (p1311_get (i) (colors)) totals 0) + 1 )) (totals)) suffix ((@Zlength Z) (totals)) (i + 1 ) i ) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) = (p1311_pairs (colors) (prices) (p) ((i + 1 )))) ”
  &&  “ (0 <= ((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) )) ”
  &&  “ (((p1311_pairs (colors) (prices) (p) (i)) + ((Znth (p1311_get (i) (colors)) totals 0) - (Znth (p1311_get (i) (colors)) suffix 0) ) ) <= 19999900000) ”
  &&  emp
).

Definition hotel_pairs_return_wit_1 :=
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (p1311_last prices p i last )) (PreH6 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH7 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 19999900000)) (PreH10 : (init_idx >= k)) (PreH11 : (p1311_pre colors prices n k p )) (PreH12 : (0 <= init_idx)) (PreH13 : (init_idx <= k)) (PreH14 : (p1311_zero totals suffix init_idx )) (PreH15 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
|--
  EX (totals_3: (@list Z))  (suffix_3: (@list Z)) ,
  “ (answer = (p1311_pairs (colors) (prices) (p) (n))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
) \/
(
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (p1311_last prices p i last )) (PreH6 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH7 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 19999900000)) (PreH10 : (init_idx >= k)) (PreH11 : (p1311_pre colors prices n k p )) (PreH12 : (0 <= init_idx)) (PreH13 : (init_idx <= k)) (PreH14 : (p1311_zero totals suffix init_idx )) (PreH15 : (p1311_pre colors prices n k p )),
  TT && emp 
|--
  “ (answer = (p1311_pairs (colors) (prices) (p) (n))) ”
  &&  emp
).

Definition hotel_pairs_return_wit_1_split_goal_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : (i >= n)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (p1311_last prices p i last )) (PreH6 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH7 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 19999900000)) (PreH10 : (init_idx >= k)) (PreH11 : (p1311_pre colors prices n k p )) (PreH12 : (0 <= init_idx)) (PreH13 : (init_idx <= k)) (PreH14 : (p1311_zero totals suffix init_idx )) (PreH15 : (p1311_pre colors prices n k p )),
  (answer = (p1311_pairs (colors) (prices) (p) (n)))
.

Definition hotel_pairs_partial_solve_wit_1 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (init_idx < k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (((total + (init_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i total init_idx 0 k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
.

Definition hotel_pairs_partial_solve_wit_2 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z)  (PreH1 : (init_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= init_idx)) (PreH4 : (init_idx <= k)) (PreH5 : (p1311_zero totals suffix init_idx )) (PreH6 : (p1311_pre colors prices n k p )),
  (IntArray.full total k ((@replace_Znth Z) (init_idx) (0) (totals)) )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
|--
  “ (init_idx < k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (((bad + (init_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bad init_idx 0 k suffix )
  **  (IntArray.full total k ((@replace_Znth Z) (init_idx) (0) (totals)) )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_3 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : (i < n)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i <= n)) (PreH5 : (p1311_last prices p i last )) (PreH6 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH7 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH8 : (0 <= answer)) (PreH9 : (answer <= 19999900000)) (PreH10 : (init_idx >= k)) (PreH11 : (p1311_pre colors prices n k p )) (PreH12 : (0 <= init_idx)) (PreH13 : (init_idx <= k)) (PreH14 : (p1311_zero totals suffix init_idx )) (PreH15 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
|--
  “ (i < n) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (((price + (i * sizeof(INT)))) # Int  |-> (Znth i prices 0))
  **  (IntArray.missing_i price i 0 n prices )
  **  (IntArray.full color n colors )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
.

Definition hotel_pairs_partial_solve_wit_4 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx < k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
|--
  “ (reset_idx < k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= reset_idx) ”
  &&  “ (reset_idx <= k) ”
  &&  “ ((p1311_get (i_2) (prices)) <= p) ”
  &&  “ (p1311_last prices p i_2 last_2 ) ”
  &&  “ (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx ) ”
  &&  “ (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2))) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 19999900000) ”
  &&  “ ((Znth i prices 0) <= p) ”
  &&  “ (i < n) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (((bad + (reset_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bad reset_idx 0 k suffix_3 )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
.

Definition hotel_pairs_partial_solve_wit_5 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z) (totals_3: (@list Z)) (suffix_3: (@list Z)) (i_2: Z) (reset_idx: Z) (last_2: Z) (answer_2: Z)  (PreH1 : (reset_idx >= k)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i_2)) (PreH4 : (i_2 < n)) (PreH5 : (0 <= reset_idx)) (PreH6 : (reset_idx <= k)) (PreH7 : ((p1311_get (i_2) (prices)) <= p)) (PreH8 : (p1311_last prices p i_2 last_2 )) (PreH9 : (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx )) (PreH10 : (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2)))) (PreH11 : (0 <= answer_2)) (PreH12 : (answer_2 <= 19999900000)) (PreH13 : ((Znth i prices 0) <= p)) (PreH14 : (i < n)) (PreH15 : (p1311_pre colors prices n k p )) (PreH16 : (0 <= i)) (PreH17 : (i <= n)) (PreH18 : (p1311_last prices p i last )) (PreH19 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH20 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH21 : (0 <= answer)) (PreH22 : (answer <= 19999900000)) (PreH23 : (init_idx >= k)) (PreH24 : (p1311_pre colors prices n k p )) (PreH25 : (0 <= init_idx)) (PreH26 : (init_idx <= k)) (PreH27 : (p1311_zero totals suffix init_idx )) (PreH28 : (p1311_pre colors prices n k p )),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
|--
  “ (reset_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i_2) ”
  &&  “ (i_2 < n) ”
  &&  “ (0 <= reset_idx) ”
  &&  “ (reset_idx <= k) ”
  &&  “ ((p1311_get (i_2) (prices)) <= p) ”
  &&  “ (p1311_last prices p i_2 last_2 ) ”
  &&  “ (p1311_reset colors totals_3 suffix_3 k i_2 reset_idx ) ”
  &&  “ (answer_2 = (p1311_pairs (colors) (prices) (p) (i_2))) ”
  &&  “ (0 <= answer_2) ”
  &&  “ (answer_2 <= 19999900000) ”
  &&  “ ((Znth i prices 0) <= p) ”
  &&  “ (i < n) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (((color + (i_2 * sizeof(INT)))) # Int  |-> (Znth i_2 colors 0))
  **  (IntArray.missing_i color i_2 0 n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_3 )
  **  (IntArray.full bad k suffix_3 )
.

Definition hotel_pairs_partial_solve_wit_6 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_idx: Z) (totals_2: (@list Z)) (suffix_2: (@list Z)) (i: Z) (last: Z) (answer: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (i < n)) (PreH3 : (p1311_pre colors prices n k p )) (PreH4 : (0 <= i)) (PreH5 : (i <= n)) (PreH6 : (p1311_last prices p i last )) (PreH7 : (p1311_tables colors totals_2 suffix_2 k i last )) (PreH8 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH9 : (0 <= answer)) (PreH10 : (answer <= 19999900000)) (PreH11 : (init_idx >= k)) (PreH12 : (p1311_pre colors prices n k p )) (PreH13 : (0 <= init_idx)) (PreH14 : (init_idx <= k)) (PreH15 : (p1311_zero totals suffix init_idx )) (PreH16 : (p1311_pre colors prices n k p )),
  (IntArray.full price n prices )
  **  (IntArray.full color n colors )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
|--
  “ ((Znth i prices 0) > p) ”
  &&  “ (i < n) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals_2 suffix_2 k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero totals suffix init_idx ) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  (((color + (i * sizeof(INT)))) # Int  |-> (Znth i colors 0))
  **  (IntArray.missing_i color i 0 n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals_2 )
  **  (IntArray.full bad k suffix_2 )
.

Definition hotel_pairs_partial_solve_wit_7 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((total + (c * sizeof(INT)))) # Int  |-> (Znth c totals 0))
  **  (IntArray.missing_i total c 0 k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
.

Definition hotel_pairs_partial_solve_wit_8 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((bad + (c * sizeof(INT)))) # Int  |-> (Znth c suffix 0))
  **  (IntArray.missing_i bad c 0 k suffix )
  **  (IntArray.full total k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_9 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((total + (c * sizeof(INT)))) # Int  |-> (Znth c totals 0))
  **  (IntArray.missing_i total c 0 k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
.

Definition hotel_pairs_partial_solve_wit_10 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
  **  (IntArray.full bad k suffix )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((bad + (c * sizeof(INT)))) # Int  |-> (Znth c suffix 0))
  **  (IntArray.missing_i bad c 0 k suffix )
  **  (IntArray.full total k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_11 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((total + (c * sizeof(INT)))) # Int  |-> (Znth c totals 0))
  **  (IntArray.missing_i total c 0 k totals )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_12 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((total + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i total c 0 k totals )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_13 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full total k totals )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((total + (c * sizeof(INT)))) # Int  |-> (Znth c totals 0))
  **  (IntArray.missing_i total c 0 k totals )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_14 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k totals )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((total + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i total c 0 k totals )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
.

Definition hotel_pairs_partial_solve_wit_15 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) > p)) (PreH8 : (p1311_last prices p i last )) (PreH9 : (p1311_tables colors totals suffix k i last )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((price + (i * sizeof(INT)))) # Int  |-> (Znth i prices 0))
  **  (IntArray.missing_i price i 0 n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
.

Definition hotel_pairs_partial_solve_wit_16 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : (p1311_pre colors prices n k p )) (PreH2 : (0 <= i)) (PreH3 : (i < n)) (PreH4 : (c = (p1311_get (i) (colors)))) (PreH5 : (0 <= c)) (PreH6 : (c < k)) (PreH7 : ((p1311_get (i) (prices)) <= p)) (PreH8 : (last = i)) (PreH9 : (p1311_reset colors totals suffix k i k )) (PreH10 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH11 : (0 <= answer)) (PreH12 : (answer <= 19999900000)) (PreH13 : (init_idx >= k)) (PreH14 : (0 <= init_idx)) (PreH15 : (init_idx <= k)) (PreH16 : (p1311_zero init_totals init_bad init_idx )) (PreH17 : (((@Zlength Z) (totals)) = k)) (PreH18 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
  **  (IntArray.full price n prices )
|--
  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((price + (i * sizeof(INT)))) # Int  |-> (Znth i prices 0))
  **  (IntArray.missing_i price i 0 n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
.

Definition hotel_pairs_partial_solve_wit_17 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
|--
  “ ((Znth i prices 0) > p) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((bad + (c * sizeof(INT)))) # Int  |-> (Znth c suffix 0))
  **  (IntArray.missing_i bad c 0 k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
.

Definition hotel_pairs_partial_solve_wit_18 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) > p)) (PreH9 : (p1311_last prices p i last )) (PreH10 : (p1311_tables colors totals suffix k i last )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
|--
  “ ((Znth i prices 0) > p) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) > p) ”
  &&  “ (p1311_last prices p i last ) ”
  &&  “ (p1311_tables colors totals suffix k i last ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((bad + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bad c 0 k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
.

Definition hotel_pairs_partial_solve_wit_19 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full bad k suffix )
  **  (IntArray.full color n colors )
|--
  “ ((Znth i prices 0) > p) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((bad + (c * sizeof(INT)))) # Int  |-> (Znth c suffix 0))
  **  (IntArray.missing_i bad c 0 k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
.

Definition hotel_pairs_partial_solve_wit_20 :=
forall (colors: (@list Z)) (prices: (@list Z)) (n: Z) (k: Z) (p: Z) (color: Z) (price: Z) (total: Z) (bad: Z) (totals: (@list Z)) (suffix: (@list Z)) (init_totals: (@list Z)) (init_bad: (@list Z)) (i: Z) (c: Z) (last: Z) (answer: Z) (init_idx: Z)  (PreH1 : ((Znth i prices 0) > p)) (PreH2 : (p1311_pre colors prices n k p )) (PreH3 : (0 <= i)) (PreH4 : (i < n)) (PreH5 : (c = (p1311_get (i) (colors)))) (PreH6 : (0 <= c)) (PreH7 : (c < k)) (PreH8 : ((p1311_get (i) (prices)) <= p)) (PreH9 : (last = i)) (PreH10 : (p1311_reset colors totals suffix k i k )) (PreH11 : (answer = (p1311_pairs (colors) (prices) (p) (i)))) (PreH12 : (0 <= answer)) (PreH13 : (answer <= 19999900000)) (PreH14 : (init_idx >= k)) (PreH15 : (0 <= init_idx)) (PreH16 : (init_idx <= k)) (PreH17 : (p1311_zero init_totals init_bad init_idx )) (PreH18 : (((@Zlength Z) (totals)) = k)) (PreH19 : (((@Zlength Z) (suffix)) = k)),
  (IntArray.full bad k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
|--
  “ ((Znth i prices 0) > p) ”
  &&  “ (p1311_pre colors prices n k p ) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (c = (p1311_get (i) (colors))) ”
  &&  “ (0 <= c) ”
  &&  “ (c < k) ”
  &&  “ ((p1311_get (i) (prices)) <= p) ”
  &&  “ (last = i) ”
  &&  “ (p1311_reset colors totals suffix k i k ) ”
  &&  “ (answer = (p1311_pairs (colors) (prices) (p) (i))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= 19999900000) ”
  &&  “ (init_idx >= k) ”
  &&  “ (0 <= init_idx) ”
  &&  “ (init_idx <= k) ”
  &&  “ (p1311_zero init_totals init_bad init_idx ) ”
  &&  “ (((@Zlength Z) (totals)) = k) ”
  &&  “ (((@Zlength Z) (suffix)) = k) ”
  &&  (((bad + (c * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i bad c 0 k suffix )
  **  (IntArray.full price n prices )
  **  (IntArray.full total k ((@replace_Znth Z) (c) (((Znth c totals 0) + 1 )) (totals)) )
  **  (IntArray.full color n colors )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_hotel_pairs_safety_wit_1 : hotel_pairs_safety_wit_1.
Axiom proof_of_hotel_pairs_safety_wit_2 : hotel_pairs_safety_wit_2.
Axiom proof_of_hotel_pairs_safety_wit_3 : hotel_pairs_safety_wit_3.
Axiom proof_of_hotel_pairs_safety_wit_4 : hotel_pairs_safety_wit_4.
Axiom proof_of_hotel_pairs_safety_wit_5 : hotel_pairs_safety_wit_5.
Axiom proof_of_hotel_pairs_safety_wit_6 : hotel_pairs_safety_wit_6.
Axiom proof_of_hotel_pairs_safety_wit_7 : hotel_pairs_safety_wit_7.
Axiom proof_of_hotel_pairs_safety_wit_8 : hotel_pairs_safety_wit_8.
Axiom proof_of_hotel_pairs_safety_wit_9 : hotel_pairs_safety_wit_9.
Axiom proof_of_hotel_pairs_safety_wit_10 : hotel_pairs_safety_wit_10.
Axiom proof_of_hotel_pairs_safety_wit_11 : hotel_pairs_safety_wit_11.
Axiom proof_of_hotel_pairs_safety_wit_12 : hotel_pairs_safety_wit_12.
Axiom proof_of_hotel_pairs_safety_wit_13 : hotel_pairs_safety_wit_13.
Axiom proof_of_hotel_pairs_safety_wit_14 : hotel_pairs_safety_wit_14.
Axiom proof_of_hotel_pairs_safety_wit_15 : hotel_pairs_safety_wit_15.
Axiom proof_of_hotel_pairs_safety_wit_16 : hotel_pairs_safety_wit_16.
Axiom proof_of_hotel_pairs_safety_wit_17 : hotel_pairs_safety_wit_17.
Axiom proof_of_hotel_pairs_safety_wit_18 : hotel_pairs_safety_wit_18.
Axiom proof_of_hotel_pairs_safety_wit_19 : hotel_pairs_safety_wit_19.
Axiom proof_of_hotel_pairs_safety_wit_20 : hotel_pairs_safety_wit_20.
Axiom proof_of_hotel_pairs_safety_wit_21 : hotel_pairs_safety_wit_21.
Axiom proof_of_hotel_pairs_safety_wit_22 : hotel_pairs_safety_wit_22.
Axiom proof_of_hotel_pairs_safety_wit_23 : hotel_pairs_safety_wit_23.
Axiom proof_of_hotel_pairs_safety_wit_24 : hotel_pairs_safety_wit_24.
Axiom proof_of_hotel_pairs_safety_wit_25 : hotel_pairs_safety_wit_25.
Axiom proof_of_hotel_pairs_safety_wit_26 : hotel_pairs_safety_wit_26.
Axiom proof_of_hotel_pairs_safety_wit_27 : hotel_pairs_safety_wit_27.
Axiom proof_of_hotel_pairs_safety_wit_28 : hotel_pairs_safety_wit_28.
Axiom proof_of_hotel_pairs_safety_wit_29 : hotel_pairs_safety_wit_29.
Axiom proof_of_hotel_pairs_safety_wit_30 : hotel_pairs_safety_wit_30.
Axiom proof_of_hotel_pairs_safety_wit_31 : hotel_pairs_safety_wit_31.
Axiom proof_of_hotel_pairs_safety_wit_32 : hotel_pairs_safety_wit_32.
Axiom proof_of_hotel_pairs_safety_wit_33 : hotel_pairs_safety_wit_33.
Axiom proof_of_hotel_pairs_entail_wit_1 : hotel_pairs_entail_wit_1.
Axiom proof_of_hotel_pairs_entail_wit_2 : hotel_pairs_entail_wit_2.
Axiom proof_of_hotel_pairs_entail_wit_3 : hotel_pairs_entail_wit_3.
Axiom proof_of_hotel_pairs_entail_wit_4 : hotel_pairs_entail_wit_4.
Axiom proof_of_hotel_pairs_entail_wit_5 : hotel_pairs_entail_wit_5.
Axiom proof_of_hotel_pairs_entail_wit_6_1 : hotel_pairs_entail_wit_6_1.
Axiom proof_of_hotel_pairs_entail_wit_6_2 : hotel_pairs_entail_wit_6_2.
Axiom proof_of_hotel_pairs_entail_wit_7_1 : hotel_pairs_entail_wit_7_1.
Axiom proof_of_hotel_pairs_entail_wit_7_2 : hotel_pairs_entail_wit_7_2.
Axiom proof_of_hotel_pairs_entail_wit_7_3 : hotel_pairs_entail_wit_7_3.
Axiom proof_of_hotel_pairs_entail_wit_7_4 : hotel_pairs_entail_wit_7_4.
Axiom proof_of_hotel_pairs_return_wit_1 : hotel_pairs_return_wit_1.
Axiom proof_of_hotel_pairs_partial_solve_wit_1 : hotel_pairs_partial_solve_wit_1.
Axiom proof_of_hotel_pairs_partial_solve_wit_2 : hotel_pairs_partial_solve_wit_2.
Axiom proof_of_hotel_pairs_partial_solve_wit_3 : hotel_pairs_partial_solve_wit_3.
Axiom proof_of_hotel_pairs_partial_solve_wit_4 : hotel_pairs_partial_solve_wit_4.
Axiom proof_of_hotel_pairs_partial_solve_wit_5 : hotel_pairs_partial_solve_wit_5.
Axiom proof_of_hotel_pairs_partial_solve_wit_6 : hotel_pairs_partial_solve_wit_6.
Axiom proof_of_hotel_pairs_partial_solve_wit_7 : hotel_pairs_partial_solve_wit_7.
Axiom proof_of_hotel_pairs_partial_solve_wit_8 : hotel_pairs_partial_solve_wit_8.
Axiom proof_of_hotel_pairs_partial_solve_wit_9 : hotel_pairs_partial_solve_wit_9.
Axiom proof_of_hotel_pairs_partial_solve_wit_10 : hotel_pairs_partial_solve_wit_10.
Axiom proof_of_hotel_pairs_partial_solve_wit_11 : hotel_pairs_partial_solve_wit_11.
Axiom proof_of_hotel_pairs_partial_solve_wit_12 : hotel_pairs_partial_solve_wit_12.
Axiom proof_of_hotel_pairs_partial_solve_wit_13 : hotel_pairs_partial_solve_wit_13.
Axiom proof_of_hotel_pairs_partial_solve_wit_14 : hotel_pairs_partial_solve_wit_14.
Axiom proof_of_hotel_pairs_partial_solve_wit_15 : hotel_pairs_partial_solve_wit_15.
Axiom proof_of_hotel_pairs_partial_solve_wit_16 : hotel_pairs_partial_solve_wit_16.
Axiom proof_of_hotel_pairs_partial_solve_wit_17 : hotel_pairs_partial_solve_wit_17.
Axiom proof_of_hotel_pairs_partial_solve_wit_18 : hotel_pairs_partial_solve_wit_18.
Axiom proof_of_hotel_pairs_partial_solve_wit_19 : hotel_pairs_partial_solve_wit_19.
Axiom proof_of_hotel_pairs_partial_solve_wit_20 : hotel_pairs_partial_solve_wit_20.

End VC_Correct.
