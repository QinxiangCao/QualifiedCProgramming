From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1966 Require Import p1966_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1966 Require Import p1966_c_program_spec.
Import p1966_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1966.p1966_lib.
Local Open Scope sac_scope.

(*----- Function sort_count -----*)

Definition sort_count_safety_wit_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (0 <= begin)) (PreH4 : (begin <= finish)) (PreH5 : (finish <= count)) (PreH6 : (((@Zlength Z) (key_values)) = count)) (PreH7 : (((@Zlength Z) (original_order)) = count)) (PreH8 : (((@Zlength Z) (original_scratch)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (IndexValues original_order count )) (PreH11 : (IndexValues original_scratch count )),
  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((finish - begin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (finish - begin )) ”
.

Definition sort_count_safety_wit_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (0 <= begin)) (PreH4 : (begin <= finish)) (PreH5 : (finish <= count)) (PreH6 : (((@Zlength Z) (key_values)) = count)) (PreH7 : (((@Zlength Z) (original_order)) = count)) (PreH8 : (((@Zlength Z) (original_scratch)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (IndexValues original_order count )) (PreH11 : (IndexValues original_scratch count )),
  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition sort_count_safety_wit_4 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
).

Definition sort_count_safety_wit_4_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition sort_count_safety_wit_4_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((INT_MIN) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
.

Definition sort_count_safety_wit_5 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (((finish - begin ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sort_count_safety_wit_6 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((finish - begin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (finish - begin )) ”
.

Definition sort_count_safety_wit_7 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sort_count_safety_wit_8 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  ((( &( "answer" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  ((( &( "right_count" ) )) # Int  |-> retval_2)
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (((retval + retval_2 ) <> (INT_MIN)) \/ (99999997 <> (-1))) ”
  &&  “ (99999997 <> 0) ”
.

Definition sort_count_safety_wit_9 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  ((( &( "answer" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  ((( &( "right_count" ) )) # Int  |-> retval_2)
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ ((retval + retval_2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (retval + retval_2 )) ”
.

Definition sort_count_safety_wit_10 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  ((( &( "answer" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  ((( &( "right_count" ) )) # Int  |-> retval_2)
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (99999997 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 99999997) ”
.

Definition sort_count_safety_wit_11 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth right order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((right + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right + 1 )) ”
.

Definition sort_count_safety_wit_12 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth right order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_13 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth left order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition sort_count_safety_wit_14 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth left order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_15 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (left_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition sort_count_safety_wit_16 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (left_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_17 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((right + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right + 1 )) ”
.

Definition sort_count_safety_wit_18 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_19 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((((answer + middle ) - left ) <> (INT_MIN)) \/ (99999997 <> (-1))) ”
  &&  “ (99999997 <> 0) ”
.

Definition sort_count_safety_wit_20 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (((answer + middle ) - left ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((answer + middle ) - left )) ”
.

Definition sort_count_safety_wit_21 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((answer + middle ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + middle )) ”
.

Definition sort_count_safety_wit_22 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left_position" ) )) # Int  |-> left_position)
  **  ((( &( "right_position" ) )) # Int  |-> right_position)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (99999997 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 99999997) ”
.

Definition sort_count_safety_wit_23 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth right order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_count_safety_wit_24 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth right order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_25 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth left order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_count_safety_wit_26 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth left order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_27 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (left_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_count_safety_wit_28 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (left_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_29 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> (((answer + middle ) - left ) % ( 99999997 ) ))
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_count_safety_wit_30 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "answer" ) )) # Int  |-> (((answer + middle ) - left ) % ( 99999997 ) ))
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  (IntArray.full order count order_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_safety_wit_31 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IntArray.full order count ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) )
  **  (IntArray.full scratch count scratch_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_count_safety_wit_32 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IntArray.full order count ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) )
  **  (IntArray.full scratch count scratch_values )
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full keys count key_values )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_count_entail_wit_1 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  ((( &( "right_count" ) )) # Int  |-> retval_2)
  **  ((( &( "left_count" ) )) # Int  |-> retval)
|--
  EX (order_values_3: (@list Z))  (scratch_values_3: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_3)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_3)) = count) ”
  &&  “ (IndexValues order_values_3 count ) ”
  &&  “ (IndexValues scratch_values_3 count ) ”
  &&  “ (begin < (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) < finish) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_3 begin (begin + ((finish - begin ) ÷ 2 ) ) finish ) ”
  &&  “ (0 <= ((retval + retval_2 ) % ( 99999997 ) )) ”
  &&  “ (((retval + retval_2 ) % ( 99999997 ) ) < 99999997) ”
  &&  “ (((retval + retval_2 ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values_3) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((begin + ((finish - begin ) ÷ 2 ) ))) ) % ( 99999997 ) )) ”
  &&  “ (begin <= begin) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (begin <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (begin = ((begin + (begin + ((finish - begin ) ÷ 2 ) ) ) - (begin + ((finish - begin ) ÷ 2 ) ) )) ”
  &&  “ (MergePrefix key_values order_values_3 scratch_values_3 begin (begin + ((finish - begin ) ÷ 2 ) ) finish begin (begin + ((finish - begin ) ÷ 2 ) ) begin ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_3 )
  **  (IntArray.full scratch count scratch_values_3 )
  **  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "right_count" ) )) # Int  |->_)
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  TT && emp 
|--
  “ (MergePrefix key_values order_values_2 scratch_values_2 begin (begin + ((finish - begin ) ÷ 2 ) ) finish begin (begin + ((finish - begin ) ÷ 2 ) ) begin ) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((retval + retval_2 ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((begin + ((finish - begin ) ÷ 2 ) ))) ) % ( 99999997 ) )) ”
  &&  “ (((retval + retval_2 ) % ( 99999997 ) ) < 99999997) ”
  &&  “ (0 <= ((retval + retval_2 ) % ( 99999997 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_2 begin (begin + ((finish - begin ) ÷ 2 ) ) finish ) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) < finish) ”
  &&  “ (begin < (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  emp
).

Definition sort_count_entail_wit_1_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (MergePrefix key_values order_values_2 scratch_values_2 begin (begin + ((finish - begin ) ÷ 2 ) ) finish begin (begin + ((finish - begin ) ÷ 2 ) ) begin )
.

Definition sort_count_entail_wit_1_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  ((begin + ((finish - begin ) ÷ 2 ) ) <= finish)
.

Definition sort_count_entail_wit_1_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (begin <= (begin + ((finish - begin ) ÷ 2 ) ))
.

Definition sort_count_entail_wit_1_split_goal_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (((retval + retval_2 ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((begin + ((finish - begin ) ÷ 2 ) ))) ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_1_split_goal_5 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (((retval + retval_2 ) % ( 99999997 ) ) < 99999997)
.

Definition sort_count_entail_wit_1_split_goal_6 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (0 <= ((retval + retval_2 ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_1_split_goal_7 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (SortedHalves key_values original_order order_values_2 begin (begin + ((finish - begin ) ÷ 2 ) ) finish )
.

Definition sort_count_entail_wit_1_split_goal_8 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  ((begin + ((finish - begin ) ÷ 2 ) ) < finish)
.

Definition sort_count_entail_wit_1_split_goal_9 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult key_values order_values order_values_2 (begin + ((finish - begin ) ÷ 2 ) ) finish )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (key_values) (order_values) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH17 : ((finish - begin ) > 1)) (PreH18 : (1 <= count)) (PreH19 : (count <= 100000)) (PreH20 : (0 <= begin)) (PreH21 : (begin <= finish)) (PreH22 : (finish <= count)) (PreH23 : (((@Zlength Z) (key_values)) = count)) (PreH24 : (((@Zlength Z) (original_order)) = count)) (PreH25 : (((@Zlength Z) (original_scratch)) = count)) (PreH26 : (HeightValues key_values )) (PreH27 : (IndexValues original_order count )) (PreH28 : (IndexValues original_scratch count )),
  (begin < (begin + ((finish - begin ) ÷ 2 ) ))
.

Definition sort_count_entail_wit_2 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_2 begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left < middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right < finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output < finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values_2 scratch_values_2 begin middle finish left right output ) ”
  &&  “ (0 <= (Znth left order_values 0)) ”
  &&  “ ((Znth left order_values 0) < count) ”
  &&  “ (0 <= (Znth right order_values 0)) ”
  &&  “ ((Znth right order_values 0) < count) ”
  &&  “ ((Znth left order_values 0) = ((@Znth Z) (left) (order_values_2) (0))) ”
  &&  “ ((Znth right order_values 0) = ((@Znth Z) (right) (order_values_2) (0))) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  TT && emp 
|--
  “ ((Znth right order_values 0) < count) ”
  &&  “ (0 <= (Znth right order_values 0)) ”
  &&  “ ((Znth left order_values 0) < count) ”
  &&  “ (0 <= (Znth left order_values 0)) ”
  &&  emp
).

Definition sort_count_entail_wit_2_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  ((Znth right order_values 0) < count)
.

Definition sort_count_entail_wit_2_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (0 <= (Znth right order_values 0))
.

Definition sort_count_entail_wit_2_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  ((Znth left order_values 0) < count)
.

Definition sort_count_entail_wit_2_split_goal_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (0 <= (Znth left order_values 0))
.

Definition sort_count_entail_wit_3_1 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth right order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_2 begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) (middle) ((right + 1 ))) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= (right + 1 )) ”
  &&  “ ((right + 1 ) <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = ((left + (right + 1 ) ) - middle )) ”
  &&  “ (MergePrefix key_values order_values_2 scratch_values_2 begin middle finish left (right + 1 ) (output + 1 ) ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  TT && emp 
|--
  “ (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right order_values 0)) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) ) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((right + 1 ))) ) % ( 99999997 ) )) ”
  &&  “ (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right order_values 0)) (scratch_values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) ((Znth right order_values 0)) (scratch_values)))) = count) ”
  &&  emp
).

Definition sort_count_entail_wit_3_1_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right order_values 0)) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) )
.

Definition sort_count_entail_wit_3_1_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (answer = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((right + 1 ))) ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_3_1_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right order_values 0)) (scratch_values)) count )
.

Definition sort_count_entail_wit_3_1_split_goal_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) ((Znth right order_values 0)) (scratch_values)))) = count)
.

Definition sort_count_entail_wit_3_2 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full scratch count ((@replace_Znth Z) (output) ((Znth left order_values 0)) (scratch_values)) )
  **  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_2 begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = (((left + 1 ) + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values_2 scratch_values_2 begin middle finish (left + 1 ) right (output + 1 ) ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  TT && emp 
|--
  “ (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left order_values 0)) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) ) ”
  &&  “ (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left order_values 0)) (scratch_values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) ((Znth left order_values 0)) (scratch_values)))) = count) ”
  &&  emp
).

Definition sort_count_entail_wit_3_2_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left order_values 0)) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) )
.

Definition sort_count_entail_wit_3_2_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left order_values 0)) (scratch_values)) count )
.

Definition sort_count_entail_wit_3_2_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) ((Znth left order_values 0)) (scratch_values)))) = count)
.

Definition sort_count_entail_wit_3_3 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (left_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_2 begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = (((left + 1 ) + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values_2 scratch_values_2 begin middle finish (left + 1 ) right (output + 1 ) ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  TT && emp 
|--
  “ (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) (left_position) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) ) ”
  &&  “ (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) (left_position) (scratch_values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) (left_position) (scratch_values)))) = count) ”
  &&  emp
).

Definition sort_count_entail_wit_3_3_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) (left_position) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) )
.

Definition sort_count_entail_wit_3_3_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) (left_position) (scratch_values)) count )
.

Definition sort_count_entail_wit_3_3_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) (left_position) (scratch_values)))) = count)
.

Definition sort_count_entail_wit_3_4 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full scratch count ((@replace_Znth Z) (output) (right_position) (scratch_values)) )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values_2 begin middle finish ) ”
  &&  “ (0 <= (((answer + middle ) - left ) % ( 99999997 ) )) ”
  &&  “ ((((answer + middle ) - left ) % ( 99999997 ) ) < 99999997) ”
  &&  “ ((((answer + middle ) - left ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values_2) (begin) (middle) ((right + 1 ))) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= (right + 1 )) ”
  &&  “ ((right + 1 ) <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = ((left + (right + 1 ) ) - middle )) ”
  &&  “ (MergePrefix key_values order_values_2 scratch_values_2 begin middle finish left (right + 1 ) (output + 1 ) ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  TT && emp 
|--
  “ (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) (right_position) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) ) ”
  &&  “ ((((answer + (begin + ((finish - begin ) ÷ 2 ) ) ) - left ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((right + 1 ))) ) % ( 99999997 ) )) ”
  &&  “ ((((answer + (begin + ((finish - begin ) ÷ 2 ) ) ) - left ) % ( 99999997 ) ) < 99999997) ”
  &&  “ (0 <= (((answer + (begin + ((finish - begin ) ÷ 2 ) ) ) - left ) % ( 99999997 ) )) ”
  &&  “ (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) (right_position) (scratch_values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) (right_position) (scratch_values)))) = count) ”
  &&  emp
).

Definition sort_count_entail_wit_3_4_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (MergePrefix key_values order_values ((@replace_Znth Z) (((left + right ) - middle )) (right_position) (scratch_values)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) )
.

Definition sort_count_entail_wit_3_4_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  ((((answer + (begin + ((finish - begin ) ÷ 2 ) ) ) - left ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) ((right + 1 ))) ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_3_4_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  ((((answer + (begin + ((finish - begin ) ÷ 2 ) ) ) - left ) % ( 99999997 ) ) < 99999997)
.

Definition sort_count_entail_wit_3_4_split_goal_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (0 <= (((answer + (begin + ((finish - begin ) ÷ 2 ) ) ) - left ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_3_4_split_goal_5 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IndexValues ((@replace_Znth Z) (((left + right ) - middle )) (right_position) (scratch_values)) count )
.

Definition sort_count_entail_wit_3_4_split_goal_6 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (((@Zlength Z) (((@replace_Znth Z) (((left + right ) - middle )) (right_position) (scratch_values)))) = count)
.

Definition sort_count_entail_wit_4 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z))  (merged_order: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (merged_order)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues merged_order count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order merged_order begin middle finish ) ”
  &&  “ (MergePrefix key_values merged_order scratch_values_2 begin middle finish middle finish finish ) ”
  &&  “ (CopyPrefix merged_order scratch_values_2 order_values_2 begin begin ) ”
  &&  “ (begin <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) )) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  TT && emp 
|--
  “ (((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (right)) ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (key_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) % ( 99999997 ) )) ”
  &&  “ (CopyPrefix key_values scratch_values order_values begin begin ) ”
  &&  “ (MergePrefix key_values key_values scratch_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish (begin + ((finish - begin ) ÷ 2 ) ) finish finish ) ”
  &&  “ (SortedHalves key_values original_order key_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish ) ”
  &&  “ (IndexValues key_values count ) ”
  &&  emp
).

Definition sort_count_entail_wit_4_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (right)) ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (key_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_4_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (CopyPrefix key_values scratch_values order_values begin begin )
.

Definition sort_count_entail_wit_4_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (MergePrefix key_values key_values scratch_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish (begin + ((finish - begin ) ÷ 2 ) ) finish finish )
.

Definition sort_count_entail_wit_4_split_goal_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (SortedHalves key_values original_order key_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish )
.

Definition sort_count_entail_wit_4_split_goal_5 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left <= middle)) (PreH23 : (middle <= right)) (PreH24 : (right <= finish)) (PreH25 : (begin <= output)) (PreH26 : (output <= finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IndexValues key_values count )
.

Definition sort_count_entail_wit_5 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IntArray.full order count ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) )
  **  (IntArray.full scratch count scratch_values )
  **  (IntArray.full keys count key_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z))  (merged_order_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (merged_order_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues merged_order_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order merged_order_2 begin middle finish ) ”
  &&  “ (MergePrefix key_values merged_order_2 scratch_values_2 begin middle finish middle finish finish ) ”
  &&  “ (CopyPrefix merged_order_2 scratch_values_2 order_values_2 begin (output + 1 ) ) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order_2) (begin) (middle) (finish)) ) % ( 99999997 ) )) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  TT && emp 
|--
  “ (((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (key_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) % ( 99999997 ) )) ”
  &&  “ (CopyPrefix key_values scratch_values ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) begin (output + 1 ) ) ”
  &&  “ (MergePrefix key_values key_values scratch_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish (begin + ((finish - begin ) ÷ 2 ) ) finish finish ) ”
  &&  “ (SortedHalves key_values original_order key_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish ) ”
  &&  “ (IndexValues key_values count ) ”
  &&  “ (IndexValues ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)))) = count) ”
  &&  emp
).

Definition sort_count_entail_wit_5_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) % ( 99999997 ) ) = ((((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) + (SliceInversions (key_values) (original_order) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) + (CrossPrefix (key_values) (key_values) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (finish)) ) % ( 99999997 ) ))
.

Definition sort_count_entail_wit_5_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (CopyPrefix key_values scratch_values ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) begin (output + 1 ) )
.

Definition sort_count_entail_wit_5_split_goal_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (MergePrefix key_values key_values scratch_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish (begin + ((finish - begin ) ÷ 2 ) ) finish finish )
.

Definition sort_count_entail_wit_5_split_goal_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (SortedHalves key_values original_order key_values begin (begin + ((finish - begin ) ÷ 2 ) ) finish )
.

Definition sort_count_entail_wit_5_split_goal_5 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IndexValues key_values count )
.

Definition sort_count_entail_wit_5_split_goal_6 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IndexValues ((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)) count )
.

Definition sort_count_entail_wit_5_split_goal_7 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (((@Zlength Z) (((@replace_Znth Z) (output) ((Znth output scratch_values 0)) (order_values)))) = count)
.

Definition sort_count_return_wit_1 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  EX (order_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (((@Zlength Z) (order_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues order_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (SortResult key_values original_order order_values_2 begin finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) )) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  TT && emp 
|--
  “ (answer = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) )) ”
  &&  “ (SortResult key_values original_order order_values begin finish ) ”
  &&  emp
).

Definition sort_count_return_wit_1_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (answer = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) ))
.

Definition sort_count_return_wit_1_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output >= finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (SortResult key_values original_order order_values begin finish )
.

Definition sort_count_return_wit_2 :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  EX (order_values: (@list Z))  (scratch_values: (@list Z)) ,
  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortResult key_values original_order order_values begin finish ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < 99999997) ”
  &&  “ (0 = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) )) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  TT && emp 
|--
  “ (0 = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) )) ”
  &&  “ (SortResult key_values original_order original_order begin finish ) ”
  &&  emp
).

Definition sort_count_return_wit_2_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  (0 = ((SliceInversions (key_values) (original_order) (begin) (finish)) % ( 99999997 ) ))
.

Definition sort_count_return_wit_2_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  (SortResult key_values original_order original_order begin finish )
.

Definition sort_count_partial_solve_wit_1_pure :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= count) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (finish >= INT_MIN)) (PreH6 : (begin >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (1 <= count)) (PreH11 : (count <= 100000)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= count)) (PreH15 : (((@Zlength Z) (key_values)) = count)) (PreH16 : (((@Zlength Z) (original_order)) = count)) (PreH17 : (((@Zlength Z) (original_scratch)) = count)) (PreH18 : (HeightValues key_values )) (PreH19 : (IndexValues original_order count )) (PreH20 : (IndexValues original_scratch count )),
  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= count) ”
).

Definition sort_count_partial_solve_wit_1_pure_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (finish >= INT_MIN)) (PreH6 : (begin >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (1 <= count)) (PreH11 : (count <= 100000)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= count)) (PreH15 : (((@Zlength Z) (key_values)) = count)) (PreH16 : (((@Zlength Z) (original_order)) = count)) (PreH17 : (((@Zlength Z) (original_scratch)) = count)) (PreH18 : (HeightValues key_values )) (PreH19 : (IndexValues original_order count )) (PreH20 : (IndexValues original_scratch count )),
  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
.

Definition sort_count_partial_solve_wit_1_pure_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (finish >= INT_MIN)) (PreH6 : (begin >= INT_MIN)) (PreH7 : (count >= INT_MIN)) (PreH8 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (1 <= count)) (PreH11 : (count <= 100000)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= count)) (PreH15 : (((@Zlength Z) (key_values)) = count)) (PreH16 : (((@Zlength Z) (original_order)) = count)) (PreH17 : (((@Zlength Z) (original_scratch)) = count)) (PreH18 : (HeightValues key_values )) (PreH19 : (IndexValues original_order count )) (PreH20 : (IndexValues original_scratch count )),
  ((( &( "left_count" ) )) # Int  |->_)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= count) ”
.

Definition sort_count_partial_solve_wit_1_aux :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (((@Zlength Z) (original_scratch)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (IndexValues original_order count )) (PreH12 : (IndexValues original_scratch count )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (((@Zlength Z) (original_scratch)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (IndexValues original_order count ) ”
  &&  “ (IndexValues original_scratch count ) ”
  &&  “ ((finish - begin ) > 1) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (((@Zlength Z) (original_scratch)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (IndexValues original_order count ) ”
  &&  “ (IndexValues original_scratch count ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count original_order )
  **  (IntArray.full scratch count original_scratch )
.

Definition sort_count_partial_solve_wit_1 := sort_count_partial_solve_wit_1_pure -> sort_count_partial_solve_wit_1_aux.

Definition sort_count_partial_solve_wit_2_pure :=
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values count )) (PreH5 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (1 <= count)) (PreH11 : (count <= 100000)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= count)) (PreH15 : (((@Zlength Z) (key_values)) = count)) (PreH16 : (((@Zlength Z) (original_order)) = count)) (PreH17 : (((@Zlength Z) (original_scratch)) = count)) (PreH18 : (HeightValues key_values )) (PreH19 : (IndexValues original_order count )) (PreH20 : (IndexValues original_scratch count )),
  ((( &( "right_count" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
) \/
(
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (finish >= INT_MIN)) (PreH7 : (begin >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH16 : (0 <= retval)) (PreH17 : (retval < 99999997)) (PreH18 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH19 : ((finish - begin ) > 1)) (PreH20 : (1 <= count)) (PreH21 : (count <= 100000)) (PreH22 : (0 <= begin)) (PreH23 : (begin <= finish)) (PreH24 : (finish <= count)) (PreH25 : (((@Zlength Z) (key_values)) = count)) (PreH26 : (((@Zlength Z) (original_order)) = count)) (PreH27 : (((@Zlength Z) (original_scratch)) = count)) (PreH28 : (HeightValues key_values )) (PreH29 : (IndexValues original_order count )) (PreH30 : (IndexValues original_scratch count )),
  ((( &( "right_count" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
).

Definition sort_count_partial_solve_wit_2_pure_split_goal_1 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (finish >= INT_MIN)) (PreH7 : (begin >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH16 : (0 <= retval)) (PreH17 : (retval < 99999997)) (PreH18 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH19 : ((finish - begin ) > 1)) (PreH20 : (1 <= count)) (PreH21 : (count <= 100000)) (PreH22 : (0 <= begin)) (PreH23 : (begin <= finish)) (PreH24 : (finish <= count)) (PreH25 : (((@Zlength Z) (key_values)) = count)) (PreH26 : (((@Zlength Z) (original_order)) = count)) (PreH27 : (((@Zlength Z) (original_scratch)) = count)) (PreH28 : (HeightValues key_values )) (PreH29 : (IndexValues original_order count )) (PreH30 : (IndexValues original_scratch count )),
  ((( &( "right_count" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
.

Definition sort_count_partial_solve_wit_2_pure_split_goal_2 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : (count <= INT_MAX)) (PreH4 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH5 : (retval <= INT_MAX)) (PreH6 : (finish >= INT_MIN)) (PreH7 : (begin >= INT_MIN)) (PreH8 : (count >= INT_MIN)) (PreH9 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH10 : (retval >= INT_MIN)) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH16 : (0 <= retval)) (PreH17 : (retval < 99999997)) (PreH18 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH19 : ((finish - begin ) > 1)) (PreH20 : (1 <= count)) (PreH21 : (count <= 100000)) (PreH22 : (0 <= begin)) (PreH23 : (begin <= finish)) (PreH24 : (finish <= count)) (PreH25 : (((@Zlength Z) (key_values)) = count)) (PreH26 : (((@Zlength Z) (original_order)) = count)) (PreH27 : (((@Zlength Z) (original_scratch)) = count)) (PreH28 : (HeightValues key_values )) (PreH29 : (IndexValues original_order count )) (PreH30 : (IndexValues original_scratch count )),
  ((( &( "right_count" ) )) # Int  |->_)
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  ((( &( "left_count" ) )) # Int  |-> retval)
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "keys" ) )) # Ptr  |-> keys)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
.

Definition sort_count_partial_solve_wit_2_aux :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (original_scratch: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values count )) (PreH5 : (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) ))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (1 <= count)) (PreH11 : (count <= 100000)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= count)) (PreH15 : (((@Zlength Z) (key_values)) = count)) (PreH16 : (((@Zlength Z) (original_order)) = count)) (PreH17 : (((@Zlength Z) (original_scratch)) = count)) (PreH18 : (HeightValues key_values )) (PreH19 : (IndexValues original_order count )) (PreH20 : (IndexValues original_scratch count )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortResult key_values original_order order_values begin (begin + ((finish - begin ) ÷ 2 ) ) ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 99999997) ”
  &&  “ (retval = ((SliceInversions (key_values) (original_order) (begin) ((begin + ((finish - begin ) ÷ 2 ) ))) % ( 99999997 ) )) ”
  &&  “ ((finish - begin ) > 1) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (((@Zlength Z) (original_scratch)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (IndexValues original_order count ) ”
  &&  “ (IndexValues original_scratch count ) ”
  &&  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_2 := sort_count_partial_solve_wit_2_pure -> sort_count_partial_solve_wit_2_aux.

Definition sort_count_partial_solve_wit_3 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (left >= middle) ”
  &&  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  (((order + (right * sizeof(INT)))) # Int  |-> (Znth right order_values 0))
  **  (IntArray.missing_i order right 0 count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_4 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (0 <= begin)) (PreH6 : (begin <= finish)) (PreH7 : (finish <= count)) (PreH8 : (((@Zlength Z) (key_values)) = count)) (PreH9 : (((@Zlength Z) (original_order)) = count)) (PreH10 : (HeightValues key_values )) (PreH11 : (((@Zlength Z) (order_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues scratch_values count )) (PreH15 : (begin < middle)) (PreH16 : (middle < finish)) (PreH17 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH18 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH19 : (0 <= answer)) (PreH20 : (answer < 99999997)) (PreH21 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH22 : (begin <= left)) (PreH23 : (left <= middle)) (PreH24 : (middle <= right)) (PreH25 : (right <= finish)) (PreH26 : (begin <= output)) (PreH27 : (output <= finish)) (PreH28 : (output = ((left + right ) - middle ))) (PreH29 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (left >= middle) ”
  &&  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 count scratch_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
.

Definition sort_count_partial_solve_wit_5 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (right >= finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  (((order + (left * sizeof(INT)))) # Int  |-> (Znth left order_values 0))
  **  (IntArray.missing_i order left 0 count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_6 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (right >= finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 count scratch_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
.

Definition sort_count_partial_solve_wit_7 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  (((order + (left * sizeof(INT)))) # Int  |-> (Znth left order_values 0))
  **  (IntArray.missing_i order left 0 count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_8 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= count)) (PreH9 : (((@Zlength Z) (key_values)) = count)) (PreH10 : (((@Zlength Z) (original_order)) = count)) (PreH11 : (HeightValues key_values )) (PreH12 : (((@Zlength Z) (order_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues order_values count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH20 : (0 <= answer)) (PreH21 : (answer < 99999997)) (PreH22 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH23 : (begin <= left)) (PreH24 : (left <= middle)) (PreH25 : (middle <= right)) (PreH26 : (right <= finish)) (PreH27 : (begin <= output)) (PreH28 : (output <= finish)) (PreH29 : (output = ((left + right ) - middle ))) (PreH30 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )),
  (IntArray.full order count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  (((order + (right * sizeof(INT)))) # Int  |-> (Znth right order_values 0))
  **  (IntArray.missing_i order right 0 count order_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_9 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (0 <= begin)) (PreH4 : (begin <= finish)) (PreH5 : (finish <= count)) (PreH6 : (((@Zlength Z) (key_values)) = count)) (PreH7 : (((@Zlength Z) (original_order)) = count)) (PreH8 : (HeightValues key_values )) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (begin < middle)) (PreH14 : (middle < finish)) (PreH15 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH16 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH17 : (0 <= answer)) (PreH18 : (answer < 99999997)) (PreH19 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH20 : (begin <= left)) (PreH21 : (left < middle)) (PreH22 : (middle <= right)) (PreH23 : (right < finish)) (PreH24 : (begin <= output)) (PreH25 : (output < finish)) (PreH26 : (output = ((left + right ) - middle ))) (PreH27 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH28 : (0 <= left_position)) (PreH29 : (left_position < count)) (PreH30 : (0 <= right_position)) (PreH31 : (right_position < count)) (PreH32 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH33 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left < middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right < finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output < finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  “ (0 <= left_position) ”
  &&  “ (left_position < count) ”
  &&  “ (0 <= right_position) ”
  &&  “ (right_position < count) ”
  &&  “ (left_position = ((@Znth Z) (left) (order_values) (0))) ”
  &&  “ (right_position = ((@Znth Z) (right) (order_values) (0))) ”
  &&  (((keys + (left_position * sizeof(INT)))) # Int  |-> (Znth left_position key_values 0))
  **  (IntArray.missing_i keys left_position 0 count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_10 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (0 <= begin)) (PreH4 : (begin <= finish)) (PreH5 : (finish <= count)) (PreH6 : (((@Zlength Z) (key_values)) = count)) (PreH7 : (((@Zlength Z) (original_order)) = count)) (PreH8 : (HeightValues key_values )) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (begin < middle)) (PreH14 : (middle < finish)) (PreH15 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH16 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH17 : (0 <= answer)) (PreH18 : (answer < 99999997)) (PreH19 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH20 : (begin <= left)) (PreH21 : (left < middle)) (PreH22 : (middle <= right)) (PreH23 : (right < finish)) (PreH24 : (begin <= output)) (PreH25 : (output < finish)) (PreH26 : (output = ((left + right ) - middle ))) (PreH27 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH28 : (0 <= left_position)) (PreH29 : (left_position < count)) (PreH30 : (0 <= right_position)) (PreH31 : (right_position < count)) (PreH32 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH33 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left < middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right < finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output < finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  “ (0 <= left_position) ”
  &&  “ (left_position < count) ”
  &&  “ (0 <= right_position) ”
  &&  “ (right_position < count) ”
  &&  “ (left_position = ((@Znth Z) (left) (order_values) (0))) ”
  &&  “ (right_position = ((@Znth Z) (right) (order_values) (0))) ”
  &&  (((keys + (right_position * sizeof(INT)))) # Int  |-> (Znth right_position key_values 0))
  **  (IntArray.missing_i keys right_position 0 count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition sort_count_partial_solve_wit_11 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) <= (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ ((Znth left_position key_values 0) <= (Znth right_position key_values 0)) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left < middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right < finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output < finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  “ (0 <= left_position) ”
  &&  “ (left_position < count) ”
  &&  “ (0 <= right_position) ”
  &&  “ (right_position < count) ”
  &&  “ (left_position = ((@Znth Z) (left) (order_values) (0))) ”
  &&  “ (right_position = ((@Znth Z) (right) (order_values) (0))) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 count scratch_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
.

Definition sort_count_partial_solve_wit_12 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (middle: Z) (answer: Z) (right: Z) (left: Z) (output: Z) (left_position: Z) (right_position: Z)  (PreH1 : ((Znth left_position key_values 0) > (Znth right_position key_values 0))) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (scratch_values)) = count)) (PreH12 : (IndexValues order_values count )) (PreH13 : (IndexValues scratch_values count )) (PreH14 : (begin < middle)) (PreH15 : (middle < finish)) (PreH16 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH17 : (SortedHalves key_values original_order order_values begin middle finish )) (PreH18 : (0 <= answer)) (PreH19 : (answer < 99999997)) (PreH20 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) ))) (PreH21 : (begin <= left)) (PreH22 : (left < middle)) (PreH23 : (middle <= right)) (PreH24 : (right < finish)) (PreH25 : (begin <= output)) (PreH26 : (output < finish)) (PreH27 : (output = ((left + right ) - middle ))) (PreH28 : (MergePrefix key_values order_values scratch_values begin middle finish left right output )) (PreH29 : (0 <= left_position)) (PreH30 : (left_position < count)) (PreH31 : (0 <= right_position)) (PreH32 : (right_position < count)) (PreH33 : (left_position = ((@Znth Z) (left) (order_values) (0)))) (PreH34 : (right_position = ((@Znth Z) (right) (order_values) (0)))),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ ((Znth left_position key_values 0) > (Znth right_position key_values 0)) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order order_values begin middle finish ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (order_values) (begin) (middle) (right)) ) % ( 99999997 ) )) ”
  &&  “ (begin <= left) ”
  &&  “ (left < middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right < finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output < finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix key_values order_values scratch_values begin middle finish left right output ) ”
  &&  “ (0 <= left_position) ”
  &&  “ (left_position < count) ”
  &&  “ (0 <= right_position) ”
  &&  “ (right_position < count) ”
  &&  “ (left_position = ((@Znth Z) (left) (order_values) (0))) ”
  &&  “ (right_position = ((@Znth Z) (right) (order_values) (0))) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 count scratch_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
.

Definition sort_count_partial_solve_wit_13 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (merged_order)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues merged_order count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order merged_order begin middle finish ) ”
  &&  “ (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish ) ”
  &&  “ (CopyPrefix merged_order scratch_values order_values begin output ) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) )) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |-> (Znth output scratch_values 0))
  **  (IntArray.missing_i scratch output 0 count scratch_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
.

Definition sort_count_partial_solve_wit_14 :=
forall (key_values: (@list Z)) (original_order: (@list Z)) (keys: Z) (order: Z) (scratch: Z) (count: Z) (begin: Z) (finish: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (merged_order: (@list Z)) (middle: Z) (output: Z) (answer: Z)  (PreH1 : (output < finish)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= begin)) (PreH5 : (begin <= finish)) (PreH6 : (finish <= count)) (PreH7 : (((@Zlength Z) (key_values)) = count)) (PreH8 : (((@Zlength Z) (original_order)) = count)) (PreH9 : (HeightValues key_values )) (PreH10 : (((@Zlength Z) (order_values)) = count)) (PreH11 : (((@Zlength Z) (merged_order)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues order_values count )) (PreH14 : (IndexValues merged_order count )) (PreH15 : (IndexValues scratch_values count )) (PreH16 : (begin < middle)) (PreH17 : (middle < finish)) (PreH18 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH19 : (SortedHalves key_values original_order merged_order begin middle finish )) (PreH20 : (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish )) (PreH21 : (CopyPrefix merged_order scratch_values order_values begin output )) (PreH22 : (begin <= output)) (PreH23 : (output <= finish)) (PreH24 : (0 <= answer)) (PreH25 : (answer < 99999997)) (PreH26 : (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) ))),
  (IntArray.full scratch count scratch_values )
  **  (IntArray.full keys count key_values )
  **  (IntArray.full order count order_values )
|--
  “ (output < finish) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= count) ”
  &&  “ (((@Zlength Z) (key_values)) = count) ”
  &&  “ (((@Zlength Z) (original_order)) = count) ”
  &&  “ (HeightValues key_values ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (merged_order)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues merged_order count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (SortedHalves key_values original_order merged_order begin middle finish ) ”
  &&  “ (MergePrefix key_values merged_order scratch_values begin middle finish middle finish finish ) ”
  &&  “ (CopyPrefix merged_order scratch_values order_values begin output ) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer < 99999997) ”
  &&  “ (answer = ((((SliceInversions (key_values) (original_order) (begin) (middle)) + (SliceInversions (key_values) (original_order) (middle) (finish)) ) + (CrossPrefix (key_values) (merged_order) (begin) (middle) (finish)) ) % ( 99999997 ) )) ”
  &&  (((order + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i order output 0 count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  (IntArray.full keys count key_values )
.

(*----- Function build_identity -----*)

Definition build_identity_safety_wit_1 :=
forall (before: (@list Z)) (order: Z) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (before)) = count)) (PreH4 : (IndexValues before count )),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full order count before )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition build_identity_safety_wit_2 :=
forall (order: Z) (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IntArray.full order count ((@replace_Znth Z) (index) (index) (values)) )
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "index" ) )) # Int  |-> index)
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition build_identity_safety_wit_3 :=
forall (order: Z) (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IntArray.full order count ((@replace_Znth Z) (index) (index) (values)) )
  **  ((( &( "order" ) )) # Ptr  |-> order)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "index" ) )) # Int  |-> index)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition build_identity_entail_wit_1 :=
(
forall (before: (@list Z)) (order: Z) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (before)) = count)) (PreH4 : (IndexValues before count )),
  (IntArray.full order count before )
|--
  EX (values: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (((@Zlength Z) (values)) = count) ”
  &&  “ (IndexValues values count ) ”
  &&  “ (IdentityPrefix values 0 ) ”
  &&  (IntArray.full order count values )
) \/
(
forall (before: (@list Z)) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (before)) = count)) (PreH4 : (IndexValues before count )),
  TT && emp 
|--
  “ (IdentityPrefix before 0 ) ”
  &&  emp
).

Definition build_identity_entail_wit_1_split_goal_1 :=
forall (before: (@list Z)) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (before)) = count)) (PreH4 : (IndexValues before count )),
  (IdentityPrefix before 0 )
.

Definition build_identity_entail_wit_2 :=
(
forall (order: Z) (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IntArray.full order count ((@replace_Znth Z) (index) (index) (values)) )
|--
  EX (values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= count) ”
  &&  “ (((@Zlength Z) (values_2)) = count) ”
  &&  “ (IndexValues values_2 count ) ”
  &&  “ (IdentityPrefix values_2 (index + 1 ) ) ”
  &&  (IntArray.full order count values_2 )
) \/
(
forall (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  TT && emp 
|--
  “ (IdentityPrefix ((@replace_Znth Z) (index) (index) (values)) (index + 1 ) ) ”
  &&  “ (IndexValues ((@replace_Znth Z) (index) (index) (values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (index) (index) (values)))) = count) ”
  &&  emp
).

Definition build_identity_entail_wit_2_split_goal_1 :=
forall (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IdentityPrefix ((@replace_Znth Z) (index) (index) (values)) (index + 1 ) )
.

Definition build_identity_entail_wit_2_split_goal_2 :=
forall (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IndexValues ((@replace_Znth Z) (index) (index) (values)) count )
.

Definition build_identity_entail_wit_2_split_goal_3 :=
forall (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (((@Zlength Z) (((@replace_Znth Z) (index) (index) (values)))) = count)
.

Definition build_identity_return_wit_1 :=
(
forall (order: Z) (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IntArray.full order count values )
|--
  EX (after: (@list Z)) ,
  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IdentityPrefix after count ) ”
  &&  (IntArray.full order count after )
) \/
(
forall (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  TT && emp 
|--
  “ (IdentityPrefix values count ) ”
  &&  emp
).

Definition build_identity_return_wit_1_split_goal_1 :=
forall (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IdentityPrefix values count )
.

Definition build_identity_partial_solve_wit_1 :=
forall (order: Z) (count: Z) (values: (@list Z)) (index: Z)  (PreH1 : (index < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (0 <= index)) (PreH5 : (index <= count)) (PreH6 : (((@Zlength Z) (values)) = count)) (PreH7 : (IndexValues values count )) (PreH8 : (IdentityPrefix values index )),
  (IntArray.full order count values )
|--
  “ (index < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= count) ”
  &&  “ (((@Zlength Z) (values)) = count) ”
  &&  “ (IndexValues values count ) ”
  &&  “ (IdentityPrefix values index ) ”
  &&  (((order + (index * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i order index 0 count values )
.

(*----- Function matchsticks -----*)

Definition matchsticks_safety_wit_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z)) (after_2: (@list Z))  (PreH1 : (((@Zlength Z) (after_2)) = count)) (PreH2 : (IndexValues after_2 count )) (PreH3 : (IdentityPrefix after_2 count )) (PreH4 : (((@Zlength Z) (after)) = count)) (PreH5 : (IndexValues after count )) (PreH6 : (IdentityPrefix after count )) (PreH7 : (1 <= count)) (PreH8 : (count <= 100000)) (PreH9 : (((@Zlength Z) (first_values)) = count)) (PreH10 : (((@Zlength Z) (second_values)) = count)) (PreH11 : (HeightValues first_values )) (PreH12 : (HeightValues second_values )) (PreH13 : (DistinctHeights first_values )) (PreH14 : (DistinctHeights second_values )) (PreH15 : (((@Zlength Z) (initial_first_order)) = count)) (PreH16 : (((@Zlength Z) (initial_second_order)) = count)) (PreH17 : (((@Zlength Z) (initial_paired)) = count)) (PreH18 : (((@Zlength Z) (initial_scratch)) = count)) (PreH19 : (IndexValues initial_first_order count )) (PreH20 : (IndexValues initial_second_order count )) (PreH21 : (IndexValues initial_paired count )) (PreH22 : (IndexValues initial_scratch count )),
  (IntArray.full second_order count after_2 )
  **  (IntArray.full first_order count after )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matchsticks_safety_wit_2 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values count )) (PreH5 : (SortResult first_values after order_values 0 count )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (after_2)) = count)) (PreH10 : (IndexValues after_2 count )) (PreH11 : (IdentityPrefix after_2 count )) (PreH12 : (((@Zlength Z) (after)) = count)) (PreH13 : (IndexValues after count )) (PreH14 : (IdentityPrefix after count )) (PreH15 : (1 <= count)) (PreH16 : (count <= 100000)) (PreH17 : (((@Zlength Z) (first_values)) = count)) (PreH18 : (((@Zlength Z) (second_values)) = count)) (PreH19 : (HeightValues first_values )) (PreH20 : (HeightValues second_values )) (PreH21 : (DistinctHeights first_values )) (PreH22 : (DistinctHeights second_values )) (PreH23 : (((@Zlength Z) (initial_first_order)) = count)) (PreH24 : (((@Zlength Z) (initial_second_order)) = count)) (PreH25 : (((@Zlength Z) (initial_paired)) = count)) (PreH26 : (((@Zlength Z) (initial_scratch)) = count)) (PreH27 : (IndexValues initial_first_order count )) (PreH28 : (IndexValues initial_second_order count )) (PreH29 : (IndexValues initial_paired count )) (PreH30 : (IndexValues initial_scratch count )),
  (IntArray.full first count first_values )
  **  (IntArray.full first_order count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  (IntArray.full second_order count after_2 )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count initial_paired )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matchsticks_safety_wit_3 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult second_values after_2 order_values_2 0 count )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (second_values) (after_2) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult first_values after order_values 0 count )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH17 : (((@Zlength Z) (after_2)) = count)) (PreH18 : (IndexValues after_2 count )) (PreH19 : (IdentityPrefix after_2 count )) (PreH20 : (((@Zlength Z) (after)) = count)) (PreH21 : (IndexValues after count )) (PreH22 : (IdentityPrefix after count )) (PreH23 : (1 <= count)) (PreH24 : (count <= 100000)) (PreH25 : (((@Zlength Z) (first_values)) = count)) (PreH26 : (((@Zlength Z) (second_values)) = count)) (PreH27 : (HeightValues first_values )) (PreH28 : (HeightValues second_values )) (PreH29 : (DistinctHeights first_values )) (PreH30 : (DistinctHeights second_values )) (PreH31 : (((@Zlength Z) (initial_first_order)) = count)) (PreH32 : (((@Zlength Z) (initial_second_order)) = count)) (PreH33 : (((@Zlength Z) (initial_paired)) = count)) (PreH34 : (((@Zlength Z) (initial_scratch)) = count)) (PreH35 : (IndexValues initial_first_order count )) (PreH36 : (IndexValues initial_second_order count )) (PreH37 : (IndexValues initial_paired count )) (PreH38 : (IndexValues initial_scratch count )),
  ((( &( "rank" ) )) # Int  |->_)
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  (IntArray.full first count first_values )
  **  (IntArray.full first_order count order_values )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  (IntArray.full paired count initial_paired )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matchsticks_safety_wit_4 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (IntArray.full paired count ((@replace_Znth Z) (first_position) (second_position) (paired_values)) )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full scratch count scratch_values )
|--
  “ ((rank + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (rank + 1 )) ”
.

Definition matchsticks_safety_wit_5 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (IntArray.full paired count ((@replace_Znth Z) (first_position) (second_position) (paired_values)) )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition matchsticks_safety_wit_6 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z))  (PreH1 : (((@Zlength Z) (after)) = count)) (PreH2 : (IndexValues after count )) (PreH3 : (IdentityPrefix after count )) (PreH4 : (rank >= count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 100000)) (PreH7 : (((@Zlength Z) (first_values)) = count)) (PreH8 : (((@Zlength Z) (second_values)) = count)) (PreH9 : (HeightValues first_values )) (PreH10 : (HeightValues second_values )) (PreH11 : (DistinctHeights first_values )) (PreH12 : (DistinctHeights second_values )) (PreH13 : (((@Zlength Z) (first_indices)) = count)) (PreH14 : (((@Zlength Z) (second_indices)) = count)) (PreH15 : (((@Zlength Z) (paired_values)) = count)) (PreH16 : (((@Zlength Z) (scratch_values)) = count)) (PreH17 : (IndexValues first_indices count )) (PreH18 : (IndexValues second_indices count )) (PreH19 : (IndexValues paired_values count )) (PreH20 : (IndexValues scratch_values count )) (PreH21 : (SortedRanking first_values first_indices )) (PreH22 : (SortedRanking second_values second_indices )) (PreH23 : (0 <= rank)) (PreH24 : (rank <= count)) (PreH25 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first_order count after )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition matchsticks_entail_wit_1 :=
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult second_values after_2 order_values_2 0 count )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (second_values) (after_2) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult first_values after order_values 0 count )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH17 : (((@Zlength Z) (after_2)) = count)) (PreH18 : (IndexValues after_2 count )) (PreH19 : (IdentityPrefix after_2 count )) (PreH20 : (((@Zlength Z) (after)) = count)) (PreH21 : (IndexValues after count )) (PreH22 : (IdentityPrefix after count )) (PreH23 : (1 <= count)) (PreH24 : (count <= 100000)) (PreH25 : (((@Zlength Z) (first_values)) = count)) (PreH26 : (((@Zlength Z) (second_values)) = count)) (PreH27 : (HeightValues first_values )) (PreH28 : (HeightValues second_values )) (PreH29 : (DistinctHeights first_values )) (PreH30 : (DistinctHeights second_values )) (PreH31 : (((@Zlength Z) (initial_first_order)) = count)) (PreH32 : (((@Zlength Z) (initial_second_order)) = count)) (PreH33 : (((@Zlength Z) (initial_paired)) = count)) (PreH34 : (((@Zlength Z) (initial_scratch)) = count)) (PreH35 : (IndexValues initial_first_order count )) (PreH36 : (IndexValues initial_second_order count )) (PreH37 : (IndexValues initial_paired count )) (PreH38 : (IndexValues initial_scratch count )),
  (IntArray.full second count second_values )
  **  (IntArray.full second_order count order_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
  **  (IntArray.full first count first_values )
  **  (IntArray.full first_order count order_values )
  **  (IntArray.full paired count initial_paired )
|--
  EX (first_indices: (@list Z))  (second_indices: (@list Z))  (paired_values: (@list Z))  (scratch_values_3: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_3)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values_3 count ) ”
  &&  “ (SortedRanking first_values first_indices ) ”
  &&  “ (SortedRanking second_values second_indices ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (RankPrefix first_indices second_indices paired_values 0 ) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values_3 )
) \/
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult second_values after_2 order_values_2 0 count )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (second_values) (after_2) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult first_values after order_values 0 count )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH17 : (((@Zlength Z) (after_2)) = count)) (PreH18 : (IndexValues after_2 count )) (PreH19 : (IdentityPrefix after_2 count )) (PreH20 : (((@Zlength Z) (after)) = count)) (PreH21 : (IndexValues after count )) (PreH22 : (IdentityPrefix after count )) (PreH23 : (1 <= count)) (PreH24 : (count <= 100000)) (PreH25 : (((@Zlength Z) (first_values)) = count)) (PreH26 : (((@Zlength Z) (second_values)) = count)) (PreH27 : (HeightValues first_values )) (PreH28 : (HeightValues second_values )) (PreH29 : (DistinctHeights first_values )) (PreH30 : (DistinctHeights second_values )) (PreH31 : (((@Zlength Z) (initial_first_order)) = count)) (PreH32 : (((@Zlength Z) (initial_second_order)) = count)) (PreH33 : (((@Zlength Z) (initial_paired)) = count)) (PreH34 : (((@Zlength Z) (initial_scratch)) = count)) (PreH35 : (IndexValues initial_first_order count )) (PreH36 : (IndexValues initial_second_order count )) (PreH37 : (IndexValues initial_paired count )) (PreH38 : (IndexValues initial_scratch count )),
  TT && emp 
|--
  “ (RankPrefix order_values order_values_2 initial_paired 0 ) ”
  &&  “ (SortedRanking second_values order_values_2 ) ”
  &&  “ (SortedRanking first_values order_values ) ”
  &&  emp
).

Definition matchsticks_entail_wit_1_split_goal_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult second_values after_2 order_values_2 0 count )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (second_values) (after_2) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult first_values after order_values 0 count )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH17 : (((@Zlength Z) (after_2)) = count)) (PreH18 : (IndexValues after_2 count )) (PreH19 : (IdentityPrefix after_2 count )) (PreH20 : (((@Zlength Z) (after)) = count)) (PreH21 : (IndexValues after count )) (PreH22 : (IdentityPrefix after count )) (PreH23 : (1 <= count)) (PreH24 : (count <= 100000)) (PreH25 : (((@Zlength Z) (first_values)) = count)) (PreH26 : (((@Zlength Z) (second_values)) = count)) (PreH27 : (HeightValues first_values )) (PreH28 : (HeightValues second_values )) (PreH29 : (DistinctHeights first_values )) (PreH30 : (DistinctHeights second_values )) (PreH31 : (((@Zlength Z) (initial_first_order)) = count)) (PreH32 : (((@Zlength Z) (initial_second_order)) = count)) (PreH33 : (((@Zlength Z) (initial_paired)) = count)) (PreH34 : (((@Zlength Z) (initial_scratch)) = count)) (PreH35 : (IndexValues initial_first_order count )) (PreH36 : (IndexValues initial_second_order count )) (PreH37 : (IndexValues initial_paired count )) (PreH38 : (IndexValues initial_scratch count )),
  (RankPrefix order_values order_values_2 initial_paired 0 )
.

Definition matchsticks_entail_wit_1_split_goal_2 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult second_values after_2 order_values_2 0 count )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (second_values) (after_2) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult first_values after order_values 0 count )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH17 : (((@Zlength Z) (after_2)) = count)) (PreH18 : (IndexValues after_2 count )) (PreH19 : (IdentityPrefix after_2 count )) (PreH20 : (((@Zlength Z) (after)) = count)) (PreH21 : (IndexValues after count )) (PreH22 : (IdentityPrefix after count )) (PreH23 : (1 <= count)) (PreH24 : (count <= 100000)) (PreH25 : (((@Zlength Z) (first_values)) = count)) (PreH26 : (((@Zlength Z) (second_values)) = count)) (PreH27 : (HeightValues first_values )) (PreH28 : (HeightValues second_values )) (PreH29 : (DistinctHeights first_values )) (PreH30 : (DistinctHeights second_values )) (PreH31 : (((@Zlength Z) (initial_first_order)) = count)) (PreH32 : (((@Zlength Z) (initial_second_order)) = count)) (PreH33 : (((@Zlength Z) (initial_paired)) = count)) (PreH34 : (((@Zlength Z) (initial_scratch)) = count)) (PreH35 : (IndexValues initial_first_order count )) (PreH36 : (IndexValues initial_second_order count )) (PreH37 : (IndexValues initial_paired count )) (PreH38 : (IndexValues initial_scratch count )),
  (SortedRanking second_values order_values_2 )
.

Definition matchsticks_entail_wit_1_split_goal_3 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z)) (retval_2: Z) (order_values_2: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values_2)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values_2 count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult second_values after_2 order_values_2 0 count )) (PreH6 : (0 <= retval_2)) (PreH7 : (retval_2 < 99999997)) (PreH8 : (retval_2 = ((SliceInversions (second_values) (after_2) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (order_values)) = count)) (PreH10 : (((@Zlength Z) (scratch_values)) = count)) (PreH11 : (IndexValues order_values count )) (PreH12 : (IndexValues scratch_values count )) (PreH13 : (SortResult first_values after order_values 0 count )) (PreH14 : (0 <= retval)) (PreH15 : (retval < 99999997)) (PreH16 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH17 : (((@Zlength Z) (after_2)) = count)) (PreH18 : (IndexValues after_2 count )) (PreH19 : (IdentityPrefix after_2 count )) (PreH20 : (((@Zlength Z) (after)) = count)) (PreH21 : (IndexValues after count )) (PreH22 : (IdentityPrefix after count )) (PreH23 : (1 <= count)) (PreH24 : (count <= 100000)) (PreH25 : (((@Zlength Z) (first_values)) = count)) (PreH26 : (((@Zlength Z) (second_values)) = count)) (PreH27 : (HeightValues first_values )) (PreH28 : (HeightValues second_values )) (PreH29 : (DistinctHeights first_values )) (PreH30 : (DistinctHeights second_values )) (PreH31 : (((@Zlength Z) (initial_first_order)) = count)) (PreH32 : (((@Zlength Z) (initial_second_order)) = count)) (PreH33 : (((@Zlength Z) (initial_paired)) = count)) (PreH34 : (((@Zlength Z) (initial_scratch)) = count)) (PreH35 : (IndexValues initial_first_order count )) (PreH36 : (IndexValues initial_second_order count )) (PreH37 : (IndexValues initial_paired count )) (PreH38 : (IndexValues initial_scratch count )),
  (SortedRanking first_values order_values )
.

Definition matchsticks_entail_wit_2 :=
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full second_order count second_indices )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  EX (first_indices_2: (@list Z))  (second_indices_2: (@list Z))  (paired_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices_2)) = count) ”
  &&  “ (((@Zlength Z) (second_indices_2)) = count) ”
  &&  “ (((@Zlength Z) (paired_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues first_indices_2 count ) ”
  &&  “ (IndexValues second_indices_2 count ) ”
  &&  “ (IndexValues paired_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (SortedRanking first_values first_indices_2 ) ”
  &&  “ (SortedRanking second_values second_indices_2 ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank < count) ”
  &&  “ (RankPrefix first_indices_2 second_indices_2 paired_values_2 rank ) ”
  &&  “ (0 <= (Znth rank first_indices 0)) ”
  &&  “ ((Znth rank first_indices 0) < count) ”
  &&  “ (0 <= (Znth rank second_indices 0)) ”
  &&  “ ((Znth rank second_indices 0) < count) ”
  &&  “ ((Znth rank first_indices 0) = ((@Znth Z) (rank) (first_indices_2) (0))) ”
  &&  “ ((Znth rank second_indices 0) = ((@Znth Z) (rank) (second_indices_2) (0))) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices_2 )
  **  (IntArray.full second_order count second_indices_2 )
  **  (IntArray.full paired count paired_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  TT && emp 
|--
  “ ((Znth rank second_indices 0) < count) ”
  &&  “ (0 <= (Znth rank second_indices 0)) ”
  &&  “ ((Znth rank first_indices 0) < count) ”
  &&  “ (0 <= (Znth rank first_indices 0)) ”
  &&  emp
).

Definition matchsticks_entail_wit_2_split_goal_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  ((Znth rank second_indices 0) < count)
.

Definition matchsticks_entail_wit_2_split_goal_2 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  (0 <= (Znth rank second_indices 0))
.

Definition matchsticks_entail_wit_2_split_goal_3 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  ((Znth rank first_indices 0) < count)
.

Definition matchsticks_entail_wit_2_split_goal_4 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  (0 <= (Znth rank first_indices 0))
.

Definition matchsticks_entail_wit_3 :=
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (IntArray.full paired count ((@replace_Znth Z) (first_position) (second_position) (paired_values)) )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full scratch count scratch_values )
|--
  EX (first_indices_2: (@list Z))  (second_indices_2: (@list Z))  (paired_values_2: (@list Z))  (scratch_values_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices_2)) = count) ”
  &&  “ (((@Zlength Z) (second_indices_2)) = count) ”
  &&  “ (((@Zlength Z) (paired_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_2)) = count) ”
  &&  “ (IndexValues first_indices_2 count ) ”
  &&  “ (IndexValues second_indices_2 count ) ”
  &&  “ (IndexValues paired_values_2 count ) ”
  &&  “ (IndexValues scratch_values_2 count ) ”
  &&  “ (SortedRanking first_values first_indices_2 ) ”
  &&  “ (SortedRanking second_values second_indices_2 ) ”
  &&  “ (0 <= (rank + 1 )) ”
  &&  “ ((rank + 1 ) <= count) ”
  &&  “ (RankPrefix first_indices_2 second_indices_2 paired_values_2 (rank + 1 ) ) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices_2 )
  **  (IntArray.full second_order count second_indices_2 )
  **  (IntArray.full paired count paired_values_2 )
  **  (IntArray.full scratch count scratch_values_2 )
) \/
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  TT && emp 
|--
  “ (RankPrefix first_indices second_indices ((@replace_Znth Z) (first_position) (second_position) (paired_values)) (rank + 1 ) ) ”
  &&  “ (IndexValues ((@replace_Znth Z) (first_position) (second_position) (paired_values)) count ) ”
  &&  “ (((@Zlength Z) (((@replace_Znth Z) (first_position) (second_position) (paired_values)))) = count) ”
  &&  emp
).

Definition matchsticks_entail_wit_3_split_goal_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (RankPrefix first_indices second_indices ((@replace_Znth Z) (first_position) (second_position) (paired_values)) (rank + 1 ) )
.

Definition matchsticks_entail_wit_3_split_goal_2 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (IndexValues ((@replace_Znth Z) (first_position) (second_position) (paired_values)) count )
.

Definition matchsticks_entail_wit_3_split_goal_3 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (((@Zlength Z) (((@replace_Znth Z) (first_position) (second_position) (paired_values)))) = count)
.

Definition matchsticks_return_wit_1 :=
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult paired_values after order_values 0 count )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (paired_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (after)) = count)) (PreH10 : (IndexValues after count )) (PreH11 : (IdentityPrefix after count )) (PreH12 : (rank >= count)) (PreH13 : (1 <= count)) (PreH14 : (count <= 100000)) (PreH15 : (((@Zlength Z) (first_values)) = count)) (PreH16 : (((@Zlength Z) (second_values)) = count)) (PreH17 : (HeightValues first_values )) (PreH18 : (HeightValues second_values )) (PreH19 : (DistinctHeights first_values )) (PreH20 : (DistinctHeights second_values )) (PreH21 : (((@Zlength Z) (first_indices)) = count)) (PreH22 : (((@Zlength Z) (second_indices)) = count)) (PreH23 : (((@Zlength Z) (paired_values)) = count)) (PreH24 : (((@Zlength Z) (scratch_values)) = count)) (PreH25 : (IndexValues first_indices count )) (PreH26 : (IndexValues second_indices count )) (PreH27 : (IndexValues paired_values count )) (PreH28 : (IndexValues scratch_values count )) (PreH29 : (SortedRanking first_values first_indices )) (PreH30 : (SortedRanking second_values second_indices )) (PreH31 : (0 <= rank)) (PreH32 : (rank <= count)) (PreH33 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full paired count paired_values )
  **  (IntArray.full first_order count order_values )
  **  (IntArray.full scratch count scratch_values_2 )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
|--
  EX (first_indices_2: (@list Z))  (second_indices_2: (@list Z))  (paired_values_2: (@list Z))  (scratch_values_3: (@list Z)) ,
  “ (((@Zlength Z) (first_indices_2)) = count) ”
  &&  “ (((@Zlength Z) (second_indices_2)) = count) ”
  &&  “ (((@Zlength Z) (paired_values_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values_3)) = count) ”
  &&  “ (IndexValues first_indices_2 count ) ”
  &&  “ (IndexValues second_indices_2 count ) ”
  &&  “ (IndexValues paired_values_2 count ) ”
  &&  “ (IndexValues scratch_values_3 count ) ”
  &&  “ (RankPairing first_values second_values paired_values_2 ) ”
  &&  “ (MinimumMatchstickSwapsModulo first_values second_values retval ) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices_2 )
  **  (IntArray.full second_order count second_indices_2 )
  **  (IntArray.full paired count paired_values_2 )
  **  (IntArray.full scratch count scratch_values_3 )
) \/
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult paired_values after order_values 0 count )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (paired_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (after)) = count)) (PreH10 : (IndexValues after count )) (PreH11 : (IdentityPrefix after count )) (PreH12 : (rank >= count)) (PreH13 : (1 <= count)) (PreH14 : (count <= 100000)) (PreH15 : (((@Zlength Z) (first_values)) = count)) (PreH16 : (((@Zlength Z) (second_values)) = count)) (PreH17 : (HeightValues first_values )) (PreH18 : (HeightValues second_values )) (PreH19 : (DistinctHeights first_values )) (PreH20 : (DistinctHeights second_values )) (PreH21 : (((@Zlength Z) (first_indices)) = count)) (PreH22 : (((@Zlength Z) (second_indices)) = count)) (PreH23 : (((@Zlength Z) (paired_values)) = count)) (PreH24 : (((@Zlength Z) (scratch_values)) = count)) (PreH25 : (IndexValues first_indices count )) (PreH26 : (IndexValues second_indices count )) (PreH27 : (IndexValues paired_values count )) (PreH28 : (IndexValues scratch_values count )) (PreH29 : (SortedRanking first_values first_indices )) (PreH30 : (SortedRanking second_values second_indices )) (PreH31 : (0 <= rank)) (PreH32 : (rank <= count)) (PreH33 : (RankPrefix first_indices second_indices paired_values rank )),
  TT && emp 
|--
  “ (MinimumMatchstickSwapsModulo first_values second_values retval ) ”
  &&  “ (RankPairing first_values second_values paired_values ) ”
  &&  emp
).

Definition matchsticks_return_wit_1_split_goal_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult paired_values after order_values 0 count )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (paired_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (after)) = count)) (PreH10 : (IndexValues after count )) (PreH11 : (IdentityPrefix after count )) (PreH12 : (rank >= count)) (PreH13 : (1 <= count)) (PreH14 : (count <= 100000)) (PreH15 : (((@Zlength Z) (first_values)) = count)) (PreH16 : (((@Zlength Z) (second_values)) = count)) (PreH17 : (HeightValues first_values )) (PreH18 : (HeightValues second_values )) (PreH19 : (DistinctHeights first_values )) (PreH20 : (DistinctHeights second_values )) (PreH21 : (((@Zlength Z) (first_indices)) = count)) (PreH22 : (((@Zlength Z) (second_indices)) = count)) (PreH23 : (((@Zlength Z) (paired_values)) = count)) (PreH24 : (((@Zlength Z) (scratch_values)) = count)) (PreH25 : (IndexValues first_indices count )) (PreH26 : (IndexValues second_indices count )) (PreH27 : (IndexValues paired_values count )) (PreH28 : (IndexValues scratch_values count )) (PreH29 : (SortedRanking first_values first_indices )) (PreH30 : (SortedRanking second_values second_indices )) (PreH31 : (0 <= rank)) (PreH32 : (rank <= count)) (PreH33 : (RankPrefix first_indices second_indices paired_values rank )),
  (MinimumMatchstickSwapsModulo first_values second_values retval )
.

Definition matchsticks_return_wit_1_split_goal_2 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values_2: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values_2)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values_2 count )) (PreH5 : (SortResult paired_values after order_values 0 count )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (paired_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (after)) = count)) (PreH10 : (IndexValues after count )) (PreH11 : (IdentityPrefix after count )) (PreH12 : (rank >= count)) (PreH13 : (1 <= count)) (PreH14 : (count <= 100000)) (PreH15 : (((@Zlength Z) (first_values)) = count)) (PreH16 : (((@Zlength Z) (second_values)) = count)) (PreH17 : (HeightValues first_values )) (PreH18 : (HeightValues second_values )) (PreH19 : (DistinctHeights first_values )) (PreH20 : (DistinctHeights second_values )) (PreH21 : (((@Zlength Z) (first_indices)) = count)) (PreH22 : (((@Zlength Z) (second_indices)) = count)) (PreH23 : (((@Zlength Z) (paired_values)) = count)) (PreH24 : (((@Zlength Z) (scratch_values)) = count)) (PreH25 : (IndexValues first_indices count )) (PreH26 : (IndexValues second_indices count )) (PreH27 : (IndexValues paired_values count )) (PreH28 : (IndexValues scratch_values count )) (PreH29 : (SortedRanking first_values first_indices )) (PreH30 : (SortedRanking second_values second_indices )) (PreH31 : (0 <= rank)) (PreH32 : (rank <= count)) (PreH33 : (RankPrefix first_indices second_indices paired_values rank )),
  (RankPairing first_values second_values paired_values )
.

Definition matchsticks_partial_solve_wit_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (initial_first_order)) = count)) (PreH10 : (((@Zlength Z) (initial_second_order)) = count)) (PreH11 : (((@Zlength Z) (initial_paired)) = count)) (PreH12 : (((@Zlength Z) (initial_scratch)) = count)) (PreH13 : (IndexValues initial_first_order count )) (PreH14 : (IndexValues initial_second_order count )) (PreH15 : (IndexValues initial_paired count )) (PreH16 : (IndexValues initial_scratch count )),
  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count initial_first_order )
  **  (IntArray.full second_order count initial_second_order )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (initial_first_order)) = count) ”
  &&  “ (IndexValues initial_first_order count ) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (initial_first_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_second_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_paired)) = count) ”
  &&  “ (((@Zlength Z) (initial_scratch)) = count) ”
  &&  “ (IndexValues initial_first_order count ) ”
  &&  “ (IndexValues initial_second_order count ) ”
  &&  “ (IndexValues initial_paired count ) ”
  &&  “ (IndexValues initial_scratch count ) ”
  &&  (IntArray.full first_order count initial_first_order )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count initial_second_order )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )
.

Definition matchsticks_partial_solve_wit_2 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z))  (PreH1 : (((@Zlength Z) (after)) = count)) (PreH2 : (IndexValues after count )) (PreH3 : (IdentityPrefix after count )) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (((@Zlength Z) (first_values)) = count)) (PreH7 : (((@Zlength Z) (second_values)) = count)) (PreH8 : (HeightValues first_values )) (PreH9 : (HeightValues second_values )) (PreH10 : (DistinctHeights first_values )) (PreH11 : (DistinctHeights second_values )) (PreH12 : (((@Zlength Z) (initial_first_order)) = count)) (PreH13 : (((@Zlength Z) (initial_second_order)) = count)) (PreH14 : (((@Zlength Z) (initial_paired)) = count)) (PreH15 : (((@Zlength Z) (initial_scratch)) = count)) (PreH16 : (IndexValues initial_first_order count )) (PreH17 : (IndexValues initial_second_order count )) (PreH18 : (IndexValues initial_paired count )) (PreH19 : (IndexValues initial_scratch count )),
  (IntArray.full first_order count after )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count initial_second_order )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (initial_second_order)) = count) ”
  &&  “ (IndexValues initial_second_order count ) ”
  &&  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IdentityPrefix after count ) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (initial_first_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_second_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_paired)) = count) ”
  &&  “ (((@Zlength Z) (initial_scratch)) = count) ”
  &&  “ (IndexValues initial_first_order count ) ”
  &&  “ (IndexValues initial_second_order count ) ”
  &&  “ (IndexValues initial_paired count ) ”
  &&  “ (IndexValues initial_scratch count ) ”
  &&  (IntArray.full second_order count initial_second_order )
  **  (IntArray.full first_order count after )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )
.

Definition matchsticks_partial_solve_wit_3 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z)) (after_2: (@list Z))  (PreH1 : (((@Zlength Z) (after_2)) = count)) (PreH2 : (IndexValues after_2 count )) (PreH3 : (IdentityPrefix after_2 count )) (PreH4 : (((@Zlength Z) (after)) = count)) (PreH5 : (IndexValues after count )) (PreH6 : (IdentityPrefix after count )) (PreH7 : (1 <= count)) (PreH8 : (count <= 100000)) (PreH9 : (((@Zlength Z) (first_values)) = count)) (PreH10 : (((@Zlength Z) (second_values)) = count)) (PreH11 : (HeightValues first_values )) (PreH12 : (HeightValues second_values )) (PreH13 : (DistinctHeights first_values )) (PreH14 : (DistinctHeights second_values )) (PreH15 : (((@Zlength Z) (initial_first_order)) = count)) (PreH16 : (((@Zlength Z) (initial_second_order)) = count)) (PreH17 : (((@Zlength Z) (initial_paired)) = count)) (PreH18 : (((@Zlength Z) (initial_scratch)) = count)) (PreH19 : (IndexValues initial_first_order count )) (PreH20 : (IndexValues initial_second_order count )) (PreH21 : (IndexValues initial_paired count )) (PreH22 : (IndexValues initial_scratch count )),
  (IntArray.full second_order count after_2 )
  **  (IntArray.full first_order count after )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count initial_paired )
  **  (IntArray.full scratch count initial_scratch )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= count) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (((@Zlength Z) (initial_scratch)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IndexValues initial_scratch count ) ”
  &&  “ (((@Zlength Z) (after_2)) = count) ”
  &&  “ (IndexValues after_2 count ) ”
  &&  “ (IdentityPrefix after_2 count ) ”
  &&  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IdentityPrefix after count ) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (initial_first_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_second_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_paired)) = count) ”
  &&  “ (((@Zlength Z) (initial_scratch)) = count) ”
  &&  “ (IndexValues initial_first_order count ) ”
  &&  “ (IndexValues initial_second_order count ) ”
  &&  “ (IndexValues initial_paired count ) ”
  &&  “ (IndexValues initial_scratch count ) ”
  &&  (IntArray.full first count first_values )
  **  (IntArray.full first_order count after )
  **  (IntArray.full scratch count initial_scratch )
  **  (IntArray.full second_order count after_2 )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count initial_paired )
.

Definition matchsticks_partial_solve_wit_4 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (initial_first_order: (@list Z)) (initial_second_order: (@list Z)) (initial_paired: (@list Z)) (initial_scratch: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (after: (@list Z)) (after_2: (@list Z)) (retval: Z) (order_values: (@list Z)) (scratch_values: (@list Z))  (PreH1 : (((@Zlength Z) (order_values)) = count)) (PreH2 : (((@Zlength Z) (scratch_values)) = count)) (PreH3 : (IndexValues order_values count )) (PreH4 : (IndexValues scratch_values count )) (PreH5 : (SortResult first_values after order_values 0 count )) (PreH6 : (0 <= retval)) (PreH7 : (retval < 99999997)) (PreH8 : (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) ))) (PreH9 : (((@Zlength Z) (after_2)) = count)) (PreH10 : (IndexValues after_2 count )) (PreH11 : (IdentityPrefix after_2 count )) (PreH12 : (((@Zlength Z) (after)) = count)) (PreH13 : (IndexValues after count )) (PreH14 : (IdentityPrefix after count )) (PreH15 : (1 <= count)) (PreH16 : (count <= 100000)) (PreH17 : (((@Zlength Z) (first_values)) = count)) (PreH18 : (((@Zlength Z) (second_values)) = count)) (PreH19 : (HeightValues first_values )) (PreH20 : (HeightValues second_values )) (PreH21 : (DistinctHeights first_values )) (PreH22 : (DistinctHeights second_values )) (PreH23 : (((@Zlength Z) (initial_first_order)) = count)) (PreH24 : (((@Zlength Z) (initial_second_order)) = count)) (PreH25 : (((@Zlength Z) (initial_paired)) = count)) (PreH26 : (((@Zlength Z) (initial_scratch)) = count)) (PreH27 : (IndexValues initial_first_order count )) (PreH28 : (IndexValues initial_second_order count )) (PreH29 : (IndexValues initial_paired count )) (PreH30 : (IndexValues initial_scratch count )),
  (IntArray.full first count first_values )
  **  (IntArray.full first_order count order_values )
  **  (IntArray.full scratch count scratch_values )
  **  (IntArray.full second_order count after_2 )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count initial_paired )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (((@Zlength Z) (after_2)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (IndexValues after_2 count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (((@Zlength Z) (order_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues order_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortResult first_values after order_values 0 count ) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval < 99999997) ”
  &&  “ (retval = ((SliceInversions (first_values) (after) (0) (count)) % ( 99999997 ) )) ”
  &&  “ (((@Zlength Z) (after_2)) = count) ”
  &&  “ (IndexValues after_2 count ) ”
  &&  “ (IdentityPrefix after_2 count ) ”
  &&  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IdentityPrefix after count ) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (initial_first_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_second_order)) = count) ”
  &&  “ (((@Zlength Z) (initial_paired)) = count) ”
  &&  “ (((@Zlength Z) (initial_scratch)) = count) ”
  &&  “ (IndexValues initial_first_order count ) ”
  &&  “ (IndexValues initial_second_order count ) ”
  &&  “ (IndexValues initial_paired count ) ”
  &&  “ (IndexValues initial_scratch count ) ”
  &&  (IntArray.full second count second_values )
  **  (IntArray.full second_order count after_2 )
  **  (IntArray.full scratch count scratch_values )
  **  (IntArray.full first count first_values )
  **  (IntArray.full first_order count order_values )
  **  (IntArray.full paired count initial_paired )
.

Definition matchsticks_partial_solve_wit_5 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (rank < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortedRanking first_values first_indices ) ”
  &&  “ (SortedRanking second_values second_indices ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= count) ”
  &&  “ (RankPrefix first_indices second_indices paired_values rank ) ”
  &&  (((first_order + (rank * sizeof(INT)))) # Int  |-> (Znth rank first_indices 0))
  **  (IntArray.missing_i first_order rank 0 count first_indices )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition matchsticks_partial_solve_wit_6 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first_order count first_indices )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (rank < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortedRanking first_values first_indices ) ”
  &&  “ (SortedRanking second_values second_indices ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= count) ”
  &&  “ (RankPrefix first_indices second_indices paired_values rank ) ”
  &&  (((second_order + (rank * sizeof(INT)))) # Int  |-> (Znth rank second_indices 0))
  **  (IntArray.missing_i second_order rank 0 count second_indices )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition matchsticks_partial_solve_wit_7 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (first_position: Z) (second_position: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (((@Zlength Z) (first_values)) = count)) (PreH4 : (((@Zlength Z) (second_values)) = count)) (PreH5 : (HeightValues first_values )) (PreH6 : (HeightValues second_values )) (PreH7 : (DistinctHeights first_values )) (PreH8 : (DistinctHeights second_values )) (PreH9 : (((@Zlength Z) (first_indices)) = count)) (PreH10 : (((@Zlength Z) (second_indices)) = count)) (PreH11 : (((@Zlength Z) (paired_values)) = count)) (PreH12 : (((@Zlength Z) (scratch_values)) = count)) (PreH13 : (IndexValues first_indices count )) (PreH14 : (IndexValues second_indices count )) (PreH15 : (IndexValues paired_values count )) (PreH16 : (IndexValues scratch_values count )) (PreH17 : (SortedRanking first_values first_indices )) (PreH18 : (SortedRanking second_values second_indices )) (PreH19 : (0 <= rank)) (PreH20 : (rank < count)) (PreH21 : (RankPrefix first_indices second_indices paired_values rank )) (PreH22 : (0 <= first_position)) (PreH23 : (first_position < count)) (PreH24 : (0 <= second_position)) (PreH25 : (second_position < count)) (PreH26 : (first_position = ((@Znth Z) (rank) (first_indices) (0)))) (PreH27 : (second_position = ((@Znth Z) (rank) (second_indices) (0)))),
  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortedRanking first_values first_indices ) ”
  &&  “ (SortedRanking second_values second_indices ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank < count) ”
  &&  “ (RankPrefix first_indices second_indices paired_values rank ) ”
  &&  “ (0 <= first_position) ”
  &&  “ (first_position < count) ”
  &&  “ (0 <= second_position) ”
  &&  “ (second_position < count) ”
  &&  “ (first_position = ((@Znth Z) (rank) (first_indices) (0))) ”
  &&  “ (second_position = ((@Znth Z) (rank) (second_indices) (0))) ”
  &&  (((paired + (first_position * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i paired first_position 0 count paired_values )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full scratch count scratch_values )
.

Definition matchsticks_partial_solve_wit_8 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z)  (PreH1 : (rank >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (((@Zlength Z) (first_values)) = count)) (PreH5 : (((@Zlength Z) (second_values)) = count)) (PreH6 : (HeightValues first_values )) (PreH7 : (HeightValues second_values )) (PreH8 : (DistinctHeights first_values )) (PreH9 : (DistinctHeights second_values )) (PreH10 : (((@Zlength Z) (first_indices)) = count)) (PreH11 : (((@Zlength Z) (second_indices)) = count)) (PreH12 : (((@Zlength Z) (paired_values)) = count)) (PreH13 : (((@Zlength Z) (scratch_values)) = count)) (PreH14 : (IndexValues first_indices count )) (PreH15 : (IndexValues second_indices count )) (PreH16 : (IndexValues paired_values count )) (PreH17 : (IndexValues scratch_values count )) (PreH18 : (SortedRanking first_values first_indices )) (PreH19 : (SortedRanking second_values second_indices )) (PreH20 : (0 <= rank)) (PreH21 : (rank <= count)) (PreH22 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full first_order count first_indices )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (rank >= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortedRanking first_values first_indices ) ”
  &&  “ (SortedRanking second_values second_indices ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= count) ”
  &&  “ (RankPrefix first_indices second_indices paired_values rank ) ”
  &&  (IntArray.full first_order count first_indices )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
.

Definition matchsticks_partial_solve_wit_9_pure :=
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z))  (PreH1 : (((@Zlength Z) (after)) = count)) (PreH2 : (IndexValues after count )) (PreH3 : (IdentityPrefix after count )) (PreH4 : (rank >= count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 100000)) (PreH7 : (((@Zlength Z) (first_values)) = count)) (PreH8 : (((@Zlength Z) (second_values)) = count)) (PreH9 : (HeightValues first_values )) (PreH10 : (HeightValues second_values )) (PreH11 : (DistinctHeights first_values )) (PreH12 : (DistinctHeights second_values )) (PreH13 : (((@Zlength Z) (first_indices)) = count)) (PreH14 : (((@Zlength Z) (second_indices)) = count)) (PreH15 : (((@Zlength Z) (paired_values)) = count)) (PreH16 : (((@Zlength Z) (scratch_values)) = count)) (PreH17 : (IndexValues first_indices count )) (PreH18 : (IndexValues second_indices count )) (PreH19 : (IndexValues paired_values count )) (PreH20 : (IndexValues scratch_values count )) (PreH21 : (SortedRanking first_values first_indices )) (PreH22 : (SortedRanking second_values second_indices )) (PreH23 : (0 <= rank)) (PreH24 : (rank <= count)) (PreH25 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first_order count after )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (HeightValues paired_values ) ”
) \/
(
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z))  (PreH1 : (rank <= INT_MAX)) (PreH2 : (count <= INT_MAX)) (PreH3 : (rank >= INT_MIN)) (PreH4 : (count >= INT_MIN)) (PreH5 : (((@Zlength Z) (after)) = count)) (PreH6 : (IndexValues after count )) (PreH7 : (IdentityPrefix after count )) (PreH8 : (rank >= count)) (PreH9 : (1 <= count)) (PreH10 : (count <= 100000)) (PreH11 : (((@Zlength Z) (first_values)) = count)) (PreH12 : (((@Zlength Z) (second_values)) = count)) (PreH13 : (HeightValues first_values )) (PreH14 : (HeightValues second_values )) (PreH15 : (DistinctHeights first_values )) (PreH16 : (DistinctHeights second_values )) (PreH17 : (((@Zlength Z) (first_indices)) = count)) (PreH18 : (((@Zlength Z) (second_indices)) = count)) (PreH19 : (((@Zlength Z) (paired_values)) = count)) (PreH20 : (((@Zlength Z) (scratch_values)) = count)) (PreH21 : (IndexValues first_indices count )) (PreH22 : (IndexValues second_indices count )) (PreH23 : (IndexValues paired_values count )) (PreH24 : (IndexValues scratch_values count )) (PreH25 : (SortedRanking first_values first_indices )) (PreH26 : (SortedRanking second_values second_indices )) (PreH27 : (0 <= rank)) (PreH28 : (rank <= count)) (PreH29 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first_order count after )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (HeightValues paired_values ) ”
).

Definition matchsticks_partial_solve_wit_9_pure_split_goal_1 :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z))  (PreH1 : (rank <= INT_MAX)) (PreH2 : (count <= INT_MAX)) (PreH3 : (rank >= INT_MIN)) (PreH4 : (count >= INT_MIN)) (PreH5 : (((@Zlength Z) (after)) = count)) (PreH6 : (IndexValues after count )) (PreH7 : (IdentityPrefix after count )) (PreH8 : (rank >= count)) (PreH9 : (1 <= count)) (PreH10 : (count <= 100000)) (PreH11 : (((@Zlength Z) (first_values)) = count)) (PreH12 : (((@Zlength Z) (second_values)) = count)) (PreH13 : (HeightValues first_values )) (PreH14 : (HeightValues second_values )) (PreH15 : (DistinctHeights first_values )) (PreH16 : (DistinctHeights second_values )) (PreH17 : (((@Zlength Z) (first_indices)) = count)) (PreH18 : (((@Zlength Z) (second_indices)) = count)) (PreH19 : (((@Zlength Z) (paired_values)) = count)) (PreH20 : (((@Zlength Z) (scratch_values)) = count)) (PreH21 : (IndexValues first_indices count )) (PreH22 : (IndexValues second_indices count )) (PreH23 : (IndexValues paired_values count )) (PreH24 : (IndexValues scratch_values count )) (PreH25 : (SortedRanking first_values first_indices )) (PreH26 : (SortedRanking second_values second_indices )) (PreH27 : (0 <= rank)) (PreH28 : (rank <= count)) (PreH29 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first_order count after )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "second" ) )) # Ptr  |-> second)
  **  ((( &( "first_order" ) )) # Ptr  |-> first_order)
  **  ((( &( "second_order" ) )) # Ptr  |-> second_order)
  **  ((( &( "paired" ) )) # Ptr  |-> paired)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "rank" ) )) # Int  |-> rank)
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (HeightValues paired_values ) ”
.

Definition matchsticks_partial_solve_wit_9_aux :=
forall (first_values: (@list Z)) (second_values: (@list Z)) (first: Z) (second: Z) (first_order: Z) (second_order: Z) (paired: Z) (scratch: Z) (count: Z) (first_indices: (@list Z)) (second_indices: (@list Z)) (paired_values: (@list Z)) (scratch_values: (@list Z)) (rank: Z) (after: (@list Z))  (PreH1 : (((@Zlength Z) (after)) = count)) (PreH2 : (IndexValues after count )) (PreH3 : (IdentityPrefix after count )) (PreH4 : (rank >= count)) (PreH5 : (1 <= count)) (PreH6 : (count <= 100000)) (PreH7 : (((@Zlength Z) (first_values)) = count)) (PreH8 : (((@Zlength Z) (second_values)) = count)) (PreH9 : (HeightValues first_values )) (PreH10 : (HeightValues second_values )) (PreH11 : (DistinctHeights first_values )) (PreH12 : (DistinctHeights second_values )) (PreH13 : (((@Zlength Z) (first_indices)) = count)) (PreH14 : (((@Zlength Z) (second_indices)) = count)) (PreH15 : (((@Zlength Z) (paired_values)) = count)) (PreH16 : (((@Zlength Z) (scratch_values)) = count)) (PreH17 : (IndexValues first_indices count )) (PreH18 : (IndexValues second_indices count )) (PreH19 : (IndexValues paired_values count )) (PreH20 : (IndexValues scratch_values count )) (PreH21 : (SortedRanking first_values first_indices )) (PreH22 : (SortedRanking second_values second_indices )) (PreH23 : (0 <= rank)) (PreH24 : (rank <= count)) (PreH25 : (RankPrefix first_indices second_indices paired_values rank )),
  (IntArray.full first_order count after )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
  **  (IntArray.full paired count paired_values )
  **  (IntArray.full scratch count scratch_values )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (HeightValues paired_values ) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (((@Zlength Z) (after)) = count) ”
  &&  “ (IndexValues after count ) ”
  &&  “ (IdentityPrefix after count ) ”
  &&  “ (rank >= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (((@Zlength Z) (first_values)) = count) ”
  &&  “ (((@Zlength Z) (second_values)) = count) ”
  &&  “ (HeightValues first_values ) ”
  &&  “ (HeightValues second_values ) ”
  &&  “ (DistinctHeights first_values ) ”
  &&  “ (DistinctHeights second_values ) ”
  &&  “ (((@Zlength Z) (first_indices)) = count) ”
  &&  “ (((@Zlength Z) (second_indices)) = count) ”
  &&  “ (((@Zlength Z) (paired_values)) = count) ”
  &&  “ (((@Zlength Z) (scratch_values)) = count) ”
  &&  “ (IndexValues first_indices count ) ”
  &&  “ (IndexValues second_indices count ) ”
  &&  “ (IndexValues paired_values count ) ”
  &&  “ (IndexValues scratch_values count ) ”
  &&  “ (SortedRanking first_values first_indices ) ”
  &&  “ (SortedRanking second_values second_indices ) ”
  &&  “ (0 <= rank) ”
  &&  “ (rank <= count) ”
  &&  “ (RankPrefix first_indices second_indices paired_values rank ) ”
  &&  (IntArray.full paired count paired_values )
  **  (IntArray.full first_order count after )
  **  (IntArray.full scratch count scratch_values )
  **  (IntArray.full first count first_values )
  **  (IntArray.full second count second_values )
  **  (IntArray.full second_order count second_indices )
.

Definition matchsticks_partial_solve_wit_9 := matchsticks_partial_solve_wit_9_pure -> matchsticks_partial_solve_wit_9_aux.

Module Type VC_Correct.


Axiom proof_of_sort_count_safety_wit_1 : sort_count_safety_wit_1.
Axiom proof_of_sort_count_safety_wit_2 : sort_count_safety_wit_2.
Axiom proof_of_sort_count_safety_wit_3 : sort_count_safety_wit_3.
Axiom proof_of_sort_count_safety_wit_4 : sort_count_safety_wit_4.
Axiom proof_of_sort_count_safety_wit_5 : sort_count_safety_wit_5.
Axiom proof_of_sort_count_safety_wit_6 : sort_count_safety_wit_6.
Axiom proof_of_sort_count_safety_wit_7 : sort_count_safety_wit_7.
Axiom proof_of_sort_count_safety_wit_8 : sort_count_safety_wit_8.
Axiom proof_of_sort_count_safety_wit_9 : sort_count_safety_wit_9.
Axiom proof_of_sort_count_safety_wit_10 : sort_count_safety_wit_10.
Axiom proof_of_sort_count_safety_wit_11 : sort_count_safety_wit_11.
Axiom proof_of_sort_count_safety_wit_12 : sort_count_safety_wit_12.
Axiom proof_of_sort_count_safety_wit_13 : sort_count_safety_wit_13.
Axiom proof_of_sort_count_safety_wit_14 : sort_count_safety_wit_14.
Axiom proof_of_sort_count_safety_wit_15 : sort_count_safety_wit_15.
Axiom proof_of_sort_count_safety_wit_16 : sort_count_safety_wit_16.
Axiom proof_of_sort_count_safety_wit_17 : sort_count_safety_wit_17.
Axiom proof_of_sort_count_safety_wit_18 : sort_count_safety_wit_18.
Axiom proof_of_sort_count_safety_wit_19 : sort_count_safety_wit_19.
Axiom proof_of_sort_count_safety_wit_20 : sort_count_safety_wit_20.
Axiom proof_of_sort_count_safety_wit_21 : sort_count_safety_wit_21.
Axiom proof_of_sort_count_safety_wit_22 : sort_count_safety_wit_22.
Axiom proof_of_sort_count_safety_wit_23 : sort_count_safety_wit_23.
Axiom proof_of_sort_count_safety_wit_24 : sort_count_safety_wit_24.
Axiom proof_of_sort_count_safety_wit_25 : sort_count_safety_wit_25.
Axiom proof_of_sort_count_safety_wit_26 : sort_count_safety_wit_26.
Axiom proof_of_sort_count_safety_wit_27 : sort_count_safety_wit_27.
Axiom proof_of_sort_count_safety_wit_28 : sort_count_safety_wit_28.
Axiom proof_of_sort_count_safety_wit_29 : sort_count_safety_wit_29.
Axiom proof_of_sort_count_safety_wit_30 : sort_count_safety_wit_30.
Axiom proof_of_sort_count_safety_wit_31 : sort_count_safety_wit_31.
Axiom proof_of_sort_count_safety_wit_32 : sort_count_safety_wit_32.
Axiom proof_of_sort_count_entail_wit_1 : sort_count_entail_wit_1.
Axiom proof_of_sort_count_entail_wit_2 : sort_count_entail_wit_2.
Axiom proof_of_sort_count_entail_wit_3_1 : sort_count_entail_wit_3_1.
Axiom proof_of_sort_count_entail_wit_3_2 : sort_count_entail_wit_3_2.
Axiom proof_of_sort_count_entail_wit_3_3 : sort_count_entail_wit_3_3.
Axiom proof_of_sort_count_entail_wit_3_4 : sort_count_entail_wit_3_4.
Axiom proof_of_sort_count_entail_wit_4 : sort_count_entail_wit_4.
Axiom proof_of_sort_count_entail_wit_5 : sort_count_entail_wit_5.
Axiom proof_of_sort_count_return_wit_1 : sort_count_return_wit_1.
Axiom proof_of_sort_count_return_wit_2 : sort_count_return_wit_2.
Axiom proof_of_sort_count_partial_solve_wit_1_pure : sort_count_partial_solve_wit_1_pure.
Axiom proof_of_sort_count_partial_solve_wit_1 : sort_count_partial_solve_wit_1.
Axiom proof_of_sort_count_partial_solve_wit_2_pure : sort_count_partial_solve_wit_2_pure.
Axiom proof_of_sort_count_partial_solve_wit_2 : sort_count_partial_solve_wit_2.
Axiom proof_of_sort_count_partial_solve_wit_3 : sort_count_partial_solve_wit_3.
Axiom proof_of_sort_count_partial_solve_wit_4 : sort_count_partial_solve_wit_4.
Axiom proof_of_sort_count_partial_solve_wit_5 : sort_count_partial_solve_wit_5.
Axiom proof_of_sort_count_partial_solve_wit_6 : sort_count_partial_solve_wit_6.
Axiom proof_of_sort_count_partial_solve_wit_7 : sort_count_partial_solve_wit_7.
Axiom proof_of_sort_count_partial_solve_wit_8 : sort_count_partial_solve_wit_8.
Axiom proof_of_sort_count_partial_solve_wit_9 : sort_count_partial_solve_wit_9.
Axiom proof_of_sort_count_partial_solve_wit_10 : sort_count_partial_solve_wit_10.
Axiom proof_of_sort_count_partial_solve_wit_11 : sort_count_partial_solve_wit_11.
Axiom proof_of_sort_count_partial_solve_wit_12 : sort_count_partial_solve_wit_12.
Axiom proof_of_sort_count_partial_solve_wit_13 : sort_count_partial_solve_wit_13.
Axiom proof_of_sort_count_partial_solve_wit_14 : sort_count_partial_solve_wit_14.
Axiom proof_of_build_identity_safety_wit_1 : build_identity_safety_wit_1.
Axiom proof_of_build_identity_safety_wit_2 : build_identity_safety_wit_2.
Axiom proof_of_build_identity_safety_wit_3 : build_identity_safety_wit_3.
Axiom proof_of_build_identity_entail_wit_1 : build_identity_entail_wit_1.
Axiom proof_of_build_identity_entail_wit_2 : build_identity_entail_wit_2.
Axiom proof_of_build_identity_return_wit_1 : build_identity_return_wit_1.
Axiom proof_of_build_identity_partial_solve_wit_1 : build_identity_partial_solve_wit_1.
Axiom proof_of_matchsticks_safety_wit_1 : matchsticks_safety_wit_1.
Axiom proof_of_matchsticks_safety_wit_2 : matchsticks_safety_wit_2.
Axiom proof_of_matchsticks_safety_wit_3 : matchsticks_safety_wit_3.
Axiom proof_of_matchsticks_safety_wit_4 : matchsticks_safety_wit_4.
Axiom proof_of_matchsticks_safety_wit_5 : matchsticks_safety_wit_5.
Axiom proof_of_matchsticks_safety_wit_6 : matchsticks_safety_wit_6.
Axiom proof_of_matchsticks_entail_wit_1 : matchsticks_entail_wit_1.
Axiom proof_of_matchsticks_entail_wit_2 : matchsticks_entail_wit_2.
Axiom proof_of_matchsticks_entail_wit_3 : matchsticks_entail_wit_3.
Axiom proof_of_matchsticks_return_wit_1 : matchsticks_return_wit_1.
Axiom proof_of_matchsticks_partial_solve_wit_1 : matchsticks_partial_solve_wit_1.
Axiom proof_of_matchsticks_partial_solve_wit_2 : matchsticks_partial_solve_wit_2.
Axiom proof_of_matchsticks_partial_solve_wit_3 : matchsticks_partial_solve_wit_3.
Axiom proof_of_matchsticks_partial_solve_wit_4 : matchsticks_partial_solve_wit_4.
Axiom proof_of_matchsticks_partial_solve_wit_5 : matchsticks_partial_solve_wit_5.
Axiom proof_of_matchsticks_partial_solve_wit_6 : matchsticks_partial_solve_wit_6.
Axiom proof_of_matchsticks_partial_solve_wit_7 : matchsticks_partial_solve_wit_7.
Axiom proof_of_matchsticks_partial_solve_wit_8 : matchsticks_partial_solve_wit_8.
Axiom proof_of_matchsticks_partial_solve_wit_9_pure : matchsticks_partial_solve_wit_9_pure.
Axiom proof_of_matchsticks_partial_solve_wit_9 : matchsticks_partial_solve_wit_9.

End VC_Correct.
