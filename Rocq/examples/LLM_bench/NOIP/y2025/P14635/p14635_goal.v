From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14635 Require Import p14635_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2025.P14635 Require Import p14635_c_program_spec.
Import p14635_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2025.P14635.p14635_lib.
Local Open Scope sac_scope.

(*----- Function sort_prices -----*)

Definition sort_prices_safety_wit_1 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (0 <= begin)) (PreH2 : (begin <= finish)) (PreH3 : (finish <= 100000)) (PreH4 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH5 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((finish - begin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (finish - begin )) ”
.

Definition sort_prices_safety_wit_2 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (0 <= begin)) (PreH2 : (begin <= finish)) (PreH3 : (finish <= 100000)) (PreH4 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH5 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_3 :=
(
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
) \/
(
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
).

Definition sort_prices_safety_wit_3_split_goal_1 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX) ”
.

Definition sort_prices_safety_wit_3_split_goal_2 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((INT_MIN) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
.

Definition sort_prices_safety_wit_4 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (((finish - begin ) <> (INT_MIN)) \/ (2 <> (-1))) ”
  &&  “ (2 <> 0) ”
.

Definition sort_prices_safety_wit_5 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((finish - begin ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (finish - begin )) ”
.

Definition sort_prices_safety_wit_6 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |->_)
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition sort_prices_safety_wit_7 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((right + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right + 1 )) ”
.

Definition sort_prices_safety_wit_8 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_9 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition sort_prices_safety_wit_10 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_11 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((left + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (left + 1 )) ”
.

Definition sort_prices_safety_wit_12 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_13 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((right + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (right + 1 )) ”
.

Definition sort_prices_safety_wit_14 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_15 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_prices_safety_wit_16 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_17 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_prices_safety_wit_18 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_19 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_prices_safety_wit_20 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> (left + 1 ))
  **  ((( &( "right" ) )) # Int  |-> right)
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_21 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_prices_safety_wit_22 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> (right + 1 ))
  **  ((( &( "output" ) )) # Int  |-> output)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_safety_wit_23 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output < finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (IntArray.full prices 100000 ((@replace_Znth Z) (output) ((Znth output buffer 0)) (values)) )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
|--
  “ ((output + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (output + 1 )) ”
.

Definition sort_prices_safety_wit_24 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output < finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (IntArray.full prices 100000 ((@replace_Znth Z) (output) ((Znth output buffer 0)) (values)) )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  ((( &( "middle" ) )) # Int  |-> middle)
  **  ((( &( "output" ) )) # Int  |-> output)
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition sort_prices_entail_wit_1 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted_2 )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (values: (@list Z))  (buffer_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (values)) ) ”
  &&  “ (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (values)) ) ”
  &&  “ (begin <= begin) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (begin <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (begin = ((begin + (begin + ((finish - begin ) ÷ 2 ) ) ) - (begin + ((finish - begin ) ÷ 2 ) ) )) ”
  &&  “ (MergePrefix values buffer_2 begin (begin + ((finish - begin ) ÷ 2 ) ) finish begin (begin + ((finish - begin ) ÷ 2 ) ) begin ) ”
  &&  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  TT && emp 
|--
  “ (MergePrefix sorted_2 buffer begin (begin + ((finish - begin ) ÷ 2 ) ) finish begin (begin + ((finish - begin ) ÷ 2 ) ) begin ) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (sorted_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (sorted_2)) ) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) < finish) ”
  &&  “ (begin < (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  emp
).

Definition sort_prices_entail_wit_1_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (MergePrefix sorted_2 buffer begin (begin + ((finish - begin ) ÷ 2 ) ) finish begin (begin + ((finish - begin ) ÷ 2 ) ) begin )
.

Definition sort_prices_entail_wit_1_split_goal_2 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((begin + ((finish - begin ) ÷ 2 ) ) <= finish)
.

Definition sort_prices_entail_wit_1_split_goal_3 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (begin <= (begin + ((finish - begin ) ÷ 2 ) ))
.

Definition sort_prices_entail_wit_1_split_goal_4 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted_2)) )
.

Definition sort_prices_entail_wit_1_split_goal_5 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (original) (0))))
.

Definition sort_prices_entail_wit_1_split_goal_6 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (sorted_2)) )
.

Definition sort_prices_entail_wit_1_split_goal_7 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (sorted_2)) )
.

Definition sort_prices_entail_wit_1_split_goal_8 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (sorted_2)) )
.

Definition sort_prices_entail_wit_1_split_goal_9 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((begin + ((finish - begin ) ÷ 2 ) ) < finish)
.

Definition sort_prices_entail_wit_1_split_goal_10 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (sorted: (@list Z)) (sorted_2: (@list Z))  (PreH1 : (((@Zlength Z) (sorted)) = 100000)) (PreH2 : (Permutation ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH3 : (increasing ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted_2)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < (begin + ((finish - begin ) ÷ 2 ) )) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted_2) (0)) = ((@Znth Z) (index) (sorted) (0))))) (PreH5 : (((@Zlength Z) (original)) = 100000)) (PreH6 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH7 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH8 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH9 : ((finish - begin ) > 1)) (PreH10 : (0 <= begin)) (PreH11 : (begin <= finish)) (PreH12 : (finish <= 100000)) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (begin < (begin + ((finish - begin ) ÷ 2 ) ))
.

Definition sort_prices_entail_wit_2_1 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
|--
  EX (values_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values_2)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values_2)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= (right + 1 )) ”
  &&  “ ((right + 1 ) <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = ((left + (right + 1 ) ) - middle )) ”
  &&  “ (MergePrefix values_2 buffer_2 begin middle finish left (right + 1 ) (output + 1 ) ) ”
  &&  (IntArray.full prices 100000 values_2 )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  TT && emp 
|--
  “ (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) ) ”
  &&  emp
).

Definition sort_prices_entail_wit_2_1_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) )
.

Definition sort_prices_entail_wit_2_2 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
|--
  EX (values_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values_2)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values_2)) ) ”
  &&  “ (begin <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = (((left + 1 ) + right ) - middle )) ”
  &&  “ (MergePrefix values_2 buffer_2 begin middle finish (left + 1 ) right (output + 1 ) ) ”
  &&  (IntArray.full prices 100000 values_2 )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  TT && emp 
|--
  “ (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) ) ”
  &&  emp
).

Definition sort_prices_entail_wit_2_2_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) )
.

Definition sort_prices_entail_wit_2_3 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth left values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
|--
  EX (values_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values_2)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values_2)) ) ”
  &&  “ (begin <= (left + 1 )) ”
  &&  “ ((left + 1 ) <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = (((left + 1 ) + right ) - middle )) ”
  &&  “ (MergePrefix values_2 buffer_2 begin middle finish (left + 1 ) right (output + 1 ) ) ”
  &&  (IntArray.full prices 100000 values_2 )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  TT && emp 
|--
  “ (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) ) ”
  &&  emp
).

Definition sort_prices_entail_wit_2_3_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth left values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish (left + 1 ) right (((left + right ) - middle ) + 1 ) )
.

Definition sort_prices_entail_wit_2_4 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full scratch 100000 ((@replace_Znth Z) (output) ((Znth right values 0)) (buffer)) )
  **  (IntArray.full prices 100000 values )
|--
  EX (values_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values_2)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values_2)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= (right + 1 )) ”
  &&  “ ((right + 1 ) <= finish) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ ((output + 1 ) = ((left + (right + 1 ) ) - middle )) ”
  &&  “ (MergePrefix values_2 buffer_2 begin middle finish left (right + 1 ) (output + 1 ) ) ”
  &&  (IntArray.full prices 100000 values_2 )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  TT && emp 
|--
  “ (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) ) ”
  &&  emp
).

Definition sort_prices_entail_wit_2_4_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (MergePrefix values ((@replace_Znth Z) (((left + right ) - middle )) ((Znth right values 0)) (buffer)) begin (begin + ((finish - begin ) ÷ 2 ) ) finish left (right + 1 ) (((left + right ) - middle ) + 1 ) )
.

Definition sort_prices_entail_wit_3 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH9 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH12 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH13 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH14 : (begin <= left)) (PreH15 : (left <= middle)) (PreH16 : (middle <= right)) (PreH17 : (right <= finish)) (PreH18 : (begin <= output)) (PreH19 : (output <= finish)) (PreH20 : (output = ((left + right ) - middle ))) (PreH21 : (MergePrefix values buffer begin middle finish left right output )),
  ((( &( "left" ) )) # Int  |-> left)
  **  ((( &( "right" ) )) # Int  |-> right)
  **  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (merged: (@list Z))  (buffer_2: (@list Z))  (values_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (begin <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (((@Zlength Z) (merged)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < begin)) /\ (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (buffer_2) (0)))) \/ (((index < begin) \/ (begin <= index)) /\ (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (merged) (0)))))) ”
  &&  (IntArray.full prices 100000 values_2 )
  **  (IntArray.full scratch 100000 buffer_2 )
  **  ((( &( "left" ) )) # Int  |->_)
  **  ((( &( "right" ) )) # Int  |->_)
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH9 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH12 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH13 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH14 : (begin <= left)) (PreH15 : (left <= middle)) (PreH16 : (middle <= right)) (PreH17 : (right <= finish)) (PreH18 : (begin <= output)) (PreH19 : (output <= finish)) (PreH20 : (output = ((left + right ) - middle ))) (PreH21 : (MergePrefix values buffer begin middle finish left right output )),
  TT && emp 
|--
  EX (merged: (@list Z)) ,
  “ (begin <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (((@Zlength Z) (merged)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < begin)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (begin <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0)))))) ”
  &&  emp
).

Definition sort_prices_entail_wit_4 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output < finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (IntArray.full prices 100000 ((@replace_Znth Z) (output) ((Znth output buffer 0)) (values)) )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (merged_2: (@list Z))  (buffer_2: (@list Z))  (values_2: (@list Z)) ,
  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (((@Zlength Z) (merged_2)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (merged_2)) ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer_2)) ) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < (output + 1 ))) /\ (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (buffer_2) (0)))) \/ (((index < begin) \/ ((output + 1 ) <= index)) /\ (((@Znth Z) (index) (values_2) (0)) = ((@Znth Z) (index) (merged_2) (0)))))) ”
  &&  (IntArray.full prices 100000 values_2 )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output < finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  TT && emp 
|--
  EX (merged_2: (@list Z)) ,
  “ (begin <= (output + 1 )) ”
  &&  “ ((output + 1 ) <= finish) ”
  &&  “ (((@Zlength Z) (merged_2)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged_2)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged_2) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (merged_2)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < (output + 1 ))) /\ (((@Znth Z) (index) (((@replace_Znth Z) (output) ((Znth output buffer 0)) (values))) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ ((output + 1 ) <= index)) /\ (((@Znth Z) (index) (((@replace_Znth Z) (output) ((Znth output buffer 0)) (values))) (0)) = ((@Znth Z) (index) (merged_2) (0)))))) ”
  &&  emp
).

Definition sort_prices_return_wit_1 :=
(
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  EX (sorted: (@list Z))  (buffer: (@list Z)) ,
  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (sorted)) ) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (sorted)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  TT && emp 
|--
  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (original) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  emp
).

Definition sort_prices_return_wit_1_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (original) (0)) = ((@Znth Z) (index) (original) (0))))
.

Definition sort_prices_return_wit_1_split_goal_2 :=
forall (original: (@list Z)) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (increasing ((@sublist Z) (begin) (finish) (original)) )
.

Definition sort_prices_return_wit_1_split_goal_3 :=
forall (original: (@list Z)) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (original)) )
.

Definition sort_prices_return_wit_1_split_goal_4 :=
forall (original: (@list Z)) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) <= 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (((@Zlength Z) (original)) = 100000)
.

Definition sort_prices_return_wit_2 :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (sorted: (@list Z))  (buffer_2: (@list Z)) ,
  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (sorted)) ) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (sorted)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original: (@list Z)) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  TT && emp 
|--
  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  emp
).

Definition sort_prices_return_wit_2_split_goal_1 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))
.

Definition sort_prices_return_wit_2_split_goal_2 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (increasing ((@sublist Z) (begin) (finish) (values)) )
.

Definition sort_prices_return_wit_2_split_goal_3 :=
forall (original: (@list Z)) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output >= finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )
.

Definition sort_prices_partial_solve_wit_1_pure :=
(
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= 100000) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
) \/
(
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((finish - begin ) > 1)) (PreH8 : (0 <= begin)) (PreH9 : (begin <= finish)) (PreH10 : (finish <= 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
).

Definition sort_prices_partial_solve_wit_1_pure_split_goal_1 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((finish - begin ) > 1)) (PreH8 : (0 <= begin)) (PreH9 : (begin <= finish)) (PreH10 : (finish <= 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
.

Definition sort_prices_partial_solve_wit_1_pure_split_goal_2 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((finish - begin ) > 1)) (PreH8 : (0 <= begin)) (PreH9 : (begin <= finish)) (PreH10 : (finish <= 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= 100000) ”
.

Definition sort_prices_partial_solve_wit_1_pure_split_goal_3 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((finish - begin ) > 1)) (PreH8 : (0 <= begin)) (PreH9 : (begin <= finish)) (PreH10 : (finish <= 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (Forall (Z.le (1)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
.

Definition sort_prices_partial_solve_wit_1_pure_split_goal_4 :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : ((finish - begin ) > 1)) (PreH8 : (0 <= begin)) (PreH9 : (begin <= finish)) (PreH10 : (finish <= 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
  **  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
.

Definition sort_prices_partial_solve_wit_1_aux :=
forall (original: (@list Z)) (initial_buffer: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z)  (PreH1 : ((finish - begin ) > 1)) (PreH2 : (0 <= begin)) (PreH3 : (begin <= finish)) (PreH4 : (finish <= 100000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (0 <= begin) ”
  &&  “ (begin <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ) ”
  &&  “ ((finish - begin ) > 1) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  (IntArray.full prices 100000 original )
  **  (IntArray.full scratch 100000 initial_buffer )
.

Definition sort_prices_partial_solve_wit_1 := sort_prices_partial_solve_wit_1_pure -> sort_prices_partial_solve_wit_1_aux.

Definition sort_prices_partial_solve_wit_2_pure :=
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH5 : ((finish - begin ) > 1)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (Forall (Z.ge (1000000000)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
) \/
(
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH9 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH10 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH11 : ((finish - begin ) > 1)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= 100000)) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
).

Definition sort_prices_partial_solve_wit_2_pure_split_goal_1 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH9 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH10 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH11 : ((finish - begin ) > 1)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= 100000)) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
.

Definition sort_prices_partial_solve_wit_2_pure_split_goal_2 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH9 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH10 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH11 : ((finish - begin ) > 1)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= 100000)) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
.

Definition sort_prices_partial_solve_wit_2_pure_split_goal_3 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH9 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH10 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH11 : ((finish - begin ) > 1)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= 100000)) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (Forall (Z.le (1)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
.

Definition sort_prices_partial_solve_wit_2_pure_split_goal_4 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (finish <= INT_MAX)) (PreH2 : (begin <= INT_MAX)) (PreH3 : ((begin + ((finish - begin ) ÷ 2 ) ) <= INT_MAX)) (PreH4 : (finish >= INT_MIN)) (PreH5 : (begin >= INT_MIN)) (PreH6 : ((begin + ((finish - begin ) ÷ 2 ) ) >= INT_MIN)) (PreH7 : (((@Zlength Z) (original)) = 100000)) (PreH8 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH9 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH10 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH11 : ((finish - begin ) > 1)) (PreH12 : (0 <= begin)) (PreH13 : (begin <= finish)) (PreH14 : (finish <= 100000)) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "middle" ) )) # Int  |-> (begin + ((finish - begin ) ÷ 2 ) ))
  **  ((( &( "prices" ) )) # Ptr  |-> prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "begin" ) )) # Int  |-> begin)
  **  ((( &( "finish" ) )) # Int  |-> finish)
|--
  “ (Forall (Z.ge (1000000000)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
.

Definition sort_prices_partial_solve_wit_2_aux :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH5 : ((finish - begin ) > 1)) (PreH6 : (0 <= begin)) (PreH7 : (begin <= finish)) (PreH8 : (finish <= 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) )),
  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (0 <= (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ ((begin + ((finish - begin ) ÷ 2 ) ) <= finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) ((begin + ((finish - begin ) ÷ 2 ) )) (finish) (sorted)) ) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (original)) ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) ) ”
  &&  “ (increasing ((@sublist Z) (begin) ((begin + ((finish - begin ) ÷ 2 ) )) (sorted)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ ((begin + ((finish - begin ) ÷ 2 ) ) <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ ((finish - begin ) > 1) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin <= finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (original)) ) ”
  &&  (IntArray.full prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_2 := sort_prices_partial_solve_wit_2_pure -> sort_prices_partial_solve_wit_2_aux.

Definition sort_prices_partial_solve_wit_3 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (left >= middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((prices + (right * sizeof(INT)))) # Int  |-> (Znth right values 0))
  **  (IntArray.missing_i prices right 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_4 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (left >= middle)) (PreH2 : (output < finish)) (PreH3 : (0 <= begin)) (PreH4 : (begin < middle)) (PreH5 : (middle < finish)) (PreH6 : (finish <= 100000)) (PreH7 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH8 : (((@Zlength Z) (original)) = 100000)) (PreH9 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH10 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH14 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH15 : (begin <= left)) (PreH16 : (left <= middle)) (PreH17 : (middle <= right)) (PreH18 : (right <= finish)) (PreH19 : (begin <= output)) (PreH20 : (output <= finish)) (PreH21 : (output = ((left + right ) - middle ))) (PreH22 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (left >= middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 100000 buffer )
  **  (IntArray.full prices 100000 values )
.

Definition sort_prices_partial_solve_wit_5 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (right >= finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((prices + (left * sizeof(INT)))) # Int  |-> (Znth left values 0))
  **  (IntArray.missing_i prices left 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_6 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right >= finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (right >= finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 100000 buffer )
  **  (IntArray.full prices 100000 values )
.

Definition sort_prices_partial_solve_wit_7 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((prices + (left * sizeof(INT)))) # Int  |-> (Znth left values 0))
  **  (IntArray.missing_i prices left 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_8 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : (right < finish)) (PreH2 : (left < middle)) (PreH3 : (output < finish)) (PreH4 : (0 <= begin)) (PreH5 : (begin < middle)) (PreH6 : (middle < finish)) (PreH7 : (finish <= 100000)) (PreH8 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH11 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH14 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH15 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH16 : (begin <= left)) (PreH17 : (left <= middle)) (PreH18 : (middle <= right)) (PreH19 : (right <= finish)) (PreH20 : (begin <= output)) (PreH21 : (output <= finish)) (PreH22 : (output = ((left + right ) - middle ))) (PreH23 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((prices + (right * sizeof(INT)))) # Int  |-> (Znth right values 0))
  **  (IntArray.missing_i prices right 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_9 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((Znth left values 0) <= (Znth right values 0)) ”
  &&  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((prices + (left * sizeof(INT)))) # Int  |-> (Znth left values 0))
  **  (IntArray.missing_i prices left 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_10 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) <= (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((Znth left values 0) <= (Znth right values 0)) ”
  &&  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 100000 buffer )
  **  (IntArray.full prices 100000 values )
.

Definition sort_prices_partial_solve_wit_11 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((Znth left values 0) > (Znth right values 0)) ”
  &&  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((prices + (right * sizeof(INT)))) # Int  |-> (Znth right values 0))
  **  (IntArray.missing_i prices right 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

Definition sort_prices_partial_solve_wit_12 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (values: (@list Z)) (buffer: (@list Z)) (middle: Z) (left: Z) (right: Z) (output: Z)  (PreH1 : ((Znth left values 0) > (Znth right values 0))) (PreH2 : (right < finish)) (PreH3 : (left < middle)) (PreH4 : (output < finish)) (PreH5 : (0 <= begin)) (PreH6 : (begin < middle)) (PreH7 : (middle < finish)) (PreH8 : (finish <= 100000)) (PreH9 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH10 : (((@Zlength Z) (original)) = 100000)) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) )) (PreH13 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) )) (PreH14 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH15 : (increasing ((@sublist Z) (begin) (middle) (values)) )) (PreH16 : (increasing ((@sublist Z) (middle) (finish) (values)) )) (PreH17 : (begin <= left)) (PreH18 : (left <= middle)) (PreH19 : (middle <= right)) (PreH20 : (right <= finish)) (PreH21 : (begin <= output)) (PreH22 : (output <= finish)) (PreH23 : (output = ((left + right ) - middle ))) (PreH24 : (MergePrefix values buffer begin middle finish left right output )),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((Znth left values 0) > (Znth right values 0)) ”
  &&  “ (right < finish) ”
  &&  “ (left < middle) ”
  &&  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (values)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (middle) (values)) ) ”
  &&  “ (increasing ((@sublist Z) (middle) (finish) (values)) ) ”
  &&  “ (begin <= left) ”
  &&  “ (left <= middle) ”
  &&  “ (middle <= right) ”
  &&  “ (right <= finish) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (output = ((left + right ) - middle )) ”
  &&  “ (MergePrefix values buffer begin middle finish left right output ) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i scratch output 0 100000 buffer )
  **  (IntArray.full prices 100000 values )
.

Definition sort_prices_partial_solve_wit_13 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output < finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (IntArray.full prices 100000 values )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (((@Zlength Z) (merged)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0)))))) ”
  &&  (((scratch + (output * sizeof(INT)))) # Int  |-> (Znth output buffer 0))
  **  (IntArray.missing_i scratch output 0 100000 buffer )
  **  (IntArray.full prices 100000 values )
.

Definition sort_prices_partial_solve_wit_14 :=
forall (original: (@list Z)) (prices: Z) (scratch: Z) (begin: Z) (finish: Z) (merged: (@list Z)) (buffer: (@list Z)) (values: (@list Z)) (middle: Z) (output: Z)  (PreH1 : (output < finish)) (PreH2 : (0 <= begin)) (PreH3 : (begin < middle)) (PreH4 : (middle < finish)) (PreH5 : (finish <= 100000)) (PreH6 : (middle = (begin + ((finish - begin ) ÷ 2 ) ))) (PreH7 : (begin <= output)) (PreH8 : (output <= finish)) (PreH9 : (((@Zlength Z) (original)) = 100000)) (PreH10 : (((@Zlength Z) (merged)) = 100000)) (PreH11 : (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) )) (PreH12 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0))))) (PreH13 : (increasing ((@sublist Z) (begin) (finish) (buffer)) )) (PreH14 : (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) )) (PreH17 : forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0))))))),
  (IntArray.full scratch 100000 buffer )
  **  (IntArray.full prices 100000 values )
|--
  “ (output < finish) ”
  &&  “ (0 <= begin) ”
  &&  “ (begin < middle) ”
  &&  “ (middle < finish) ”
  &&  “ (finish <= 100000) ”
  &&  “ (middle = (begin + ((finish - begin ) ÷ 2 ) )) ”
  &&  “ (begin <= output) ”
  &&  “ (output <= finish) ”
  &&  “ (((@Zlength Z) (original)) = 100000) ”
  &&  “ (((@Zlength Z) (merged)) = 100000) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (original)) ((@sublist Z) (begin) (finish) (merged)) ) ”
  &&  “ forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < begin) \/ (finish <= index))) -> (((@Znth Z) (index) (merged) (0)) = ((@Znth Z) (index) (original) (0)))) ”
  &&  “ (increasing ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Permutation ((@sublist Z) (begin) (finish) (merged)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (begin) (finish) (buffer)) ) ”
  &&  “ forall (index : Z), (((0 <= index) /\ (index < 100000)) -> ((((begin <= index) /\ (index < output)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (buffer) (0)))) \/ (((index < begin) \/ (output <= index)) /\ (((@Znth Z) (index) (values) (0)) = ((@Znth Z) (index) (merged) (0)))))) ”
  &&  (((prices + (output * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i prices output 0 100000 values )
  **  (IntArray.full scratch 100000 buffer )
.

(*----- Function maximum_candies -----*)

Definition maximum_candies_safety_wit_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 1000000000000000000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH7 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH8 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "cheapest_pair" ) )) # Int  |->_)
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (2000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2000000000) ”
.

Definition maximum_candies_safety_wit_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 1000000000000000000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH7 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH8 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "kind" ) )) # Int  |->_)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> 2000000000)
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_candies_safety_wit_3 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "pair_price" ) )) # Int  |->_)
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (((Znth kind original_odd 0) + (Znth kind original_even 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth kind original_odd 0) + (Znth kind original_even 0) )) ”
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "pair_price" ) )) # Int  |->_)
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (((Znth kind original_odd 0) + (Znth kind original_even 0) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth kind original_odd 0) + (Znth kind original_even 0) )) ”
).

Definition maximum_candies_safety_wit_3_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "pair_price" ) )) # Int  |->_)
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (((Znth kind original_odd 0) + (Znth kind original_even 0) ) <= INT_MAX) ”
.

Definition maximum_candies_safety_wit_3_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "pair_price" ) )) # Int  |->_)
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((INT_MIN) <= ((Znth kind original_odd 0) + (Znth kind original_even 0) )) ”
.

Definition maximum_candies_safety_wit_4 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) < cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> ((Znth kind original_odd 0) + (Znth kind original_even 0) ))
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((kind + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (kind + 1 )) ”
.

Definition maximum_candies_safety_wit_5 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) < cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> ((Znth kind original_odd 0) + (Znth kind original_even 0) ))
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_candies_safety_wit_6 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) >= cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ ((kind + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (kind + 1 )) ”
.

Definition maximum_candies_safety_wit_7 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) >= cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "kind" ) )) # Int  |-> kind)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_candies_safety_wit_8 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_candies_safety_wit_9 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "prefix_cost" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition maximum_candies_safety_wit_10 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ ((2 * (budget ÷ cheapest_pair ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * (budget ÷ cheapest_pair ) )) ”
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ ((2 * (budget ÷ cheapest_pair ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * (budget ÷ cheapest_pair ) )) ”
).

Definition maximum_candies_safety_wit_10_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ ((2 * (budget ÷ cheapest_pair ) ) <= INT64_MAX) ”
.

Definition maximum_candies_safety_wit_10_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ ((INT64_MIN) <= (2 * (budget ÷ cheapest_pair ) )) ”
.

Definition maximum_candies_safety_wit_11 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ ((budget <> (INT64_MIN)) \/ (cheapest_pair <> (-1))) ”
  &&  “ (cheapest_pair <> 0) ”
.

Definition maximum_candies_safety_wit_12 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "answer" ) )) # Int64  |->_)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximum_candies_safety_wit_13 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((( &( "singles" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int64  |-> (2 * (budget ÷ cheapest_pair ) ))
  **  ((( &( "prefix_cost" ) )) # Int64  |-> 0)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  (IntArray.full even_prices 100000 original_even )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_candies_safety_wit_14 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> prefix_cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> prefix_cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
).

Definition maximum_candies_safety_wit_14_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> prefix_cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= INT64_MAX) ”
.

Definition maximum_candies_safety_wit_14_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> prefix_cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((INT64_MIN) <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
.

Definition maximum_candies_safety_wit_15 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> prefix_cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((singles - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (singles - 1 )) ”
.

Definition maximum_candies_safety_wit_16 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> prefix_cost)
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_candies_safety_wit_17 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) )) ”
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) )) ”
).

Definition maximum_candies_safety_wit_17_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= INT64_MAX) ”
.

Definition maximum_candies_safety_wit_17_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((INT64_MIN) <= (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) )) ”
.

Definition maximum_candies_safety_wit_18 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) )) ”
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) )) ”
).

Definition maximum_candies_safety_wit_18_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) <= INT64_MAX) ”
.

Definition maximum_candies_safety_wit_18_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((INT64_MIN) <= (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) )) ”
.

Definition maximum_candies_safety_wit_19 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) <> (INT64_MIN)) \/ (cheapest_pair <> (-1))) ”
  &&  “ (cheapest_pair <> 0) ”
.

Definition maximum_candies_safety_wit_20 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) )) ”
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) <= INT64_MAX) ”
  &&  “ ((INT64_MIN) <= (budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) )) ”
).

Definition maximum_candies_safety_wit_20_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) <= INT64_MAX) ”
.

Definition maximum_candies_safety_wit_20_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((INT64_MIN) <= (budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) )) ”
.

Definition maximum_candies_safety_wit_21 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((( &( "candidate" ) )) # Int64  |->_)
  **  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition maximum_candies_safety_wit_22 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ))
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((singles + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (singles + 1 )) ”
.

Definition maximum_candies_safety_wit_23 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ))
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_candies_safety_wit_24 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ ((singles + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (singles + 1 )) ”
.

Definition maximum_candies_safety_wit_25 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  ((( &( "odd_prices" ) )) # Ptr  |-> odd_prices)
  **  ((( &( "even_prices" ) )) # Ptr  |-> even_prices)
  **  ((( &( "scratch" ) )) # Ptr  |-> scratch)
  **  ((( &( "count" ) )) # Int  |-> count)
  **  ((( &( "budget" ) )) # Int64  |-> budget)
  **  ((( &( "singles" ) )) # Int  |-> singles)
  **  ((( &( "cheapest_pair" ) )) # Int  |-> cheapest_pair)
  **  ((( &( "prefix_cost" ) )) # Int64  |-> (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
  **  ((( &( "answer" ) )) # Int64  |-> answer)
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition maximum_candies_entail_wit_1 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 1000000000000000000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH7 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH8 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (2 <= 2000000000) ”
  &&  “ (2000000000 <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even 0 2000000000 ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 1000000000000000000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH7 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH8 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  TT && emp 
|--
  “ (CheapestPairPrefix original_odd original_even 0 2000000000 ) ”
  &&  emp
).

Definition maximum_candies_entail_wit_1_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z)  (PreH1 : (1 <= count)) (PreH2 : (count <= 100000)) (PreH3 : (1 <= budget)) (PreH4 : (budget <= 1000000000000000000)) (PreH5 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH6 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH7 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH8 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (CheapestPairPrefix original_odd original_even 0 2000000000 )
.

Definition maximum_candies_entail_wit_2_1 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) < cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (0 <= (kind + 1 )) ”
  &&  “ ((kind + 1 ) <= count) ”
  &&  “ (2 <= ((Znth kind original_odd 0) + (Znth kind original_even 0) )) ”
  &&  “ (((Znth kind original_odd 0) + (Znth kind original_even 0) ) <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even (kind + 1 ) ((Znth kind original_odd 0) + (Znth kind original_even 0) ) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) < cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  TT && emp 
|--
  “ (CheapestPairPrefix original_odd original_even (kind + 1 ) ((Znth kind original_odd 0) + (Znth kind original_even 0) ) ) ”
  &&  “ (2 <= ((Znth kind original_odd 0) + (Znth kind original_even 0) )) ”
  &&  emp
).

Definition maximum_candies_entail_wit_2_1_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) < cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (CheapestPairPrefix original_odd original_even (kind + 1 ) ((Znth kind original_odd 0) + (Znth kind original_even 0) ) )
.

Definition maximum_candies_entail_wit_2_1_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) < cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (2 <= ((Znth kind original_odd 0) + (Znth kind original_even 0) ))
.

Definition maximum_candies_entail_wit_2_2 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) >= cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (0 <= (kind + 1 )) ”
  &&  “ ((kind + 1 ) <= count) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even (kind + 1 ) cheapest_pair ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) >= cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  TT && emp 
|--
  “ (CheapestPairPrefix original_odd original_even (kind + 1 ) cheapest_pair ) ”
  &&  emp
).

Definition maximum_candies_entail_wit_2_2_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (((Znth kind original_odd 0) + (Znth kind original_even 0) ) >= cheapest_pair)) (PreH2 : (kind < count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (0 <= kind)) (PreH8 : (kind <= count)) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH12 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (CheapestPairPrefix original_odd original_even (kind + 1 ) cheapest_pair )
.

Definition maximum_candies_entail_wit_3 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z)) (buffer: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full scratch 100000 buffer )
  **  (IntArray.full even_prices 100000 original_even )
|--
  EX (sorted_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (count + 1 )) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even count cheapest_pair ) ”
  &&  “ (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 100000000000000) ”
  &&  “ (0 <= budget) ”
  &&  “ (0 = (sum (((@sublist Z) (0) ((1 - 1 )) (sorted_2))))) ”
  &&  “ (0 <= (2 * (budget ÷ cheapest_pair ) )) ”
  &&  “ ((2 * (budget ÷ cheapest_pair ) ) <= budget) ”
  &&  “ (PrefixBest ((@sublist Z) (0) (count) (sorted_2)) budget cheapest_pair 1 (2 * (budget ÷ cheapest_pair ) ) ) ”
  &&  (IntArray.full odd_prices 100000 sorted_2 )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  TT && emp 
|--
  “ (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair 1 (2 * (budget ÷ cheapest_pair ) ) ) ”
  &&  “ ((2 * (budget ÷ cheapest_pair ) ) <= budget) ”
  &&  “ (0 <= (2 * (budget ÷ cheapest_pair ) )) ”
  &&  “ (0 = (sum (((@sublist Z) (0) ((1 - 1 )) (sorted))))) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) ) ”
  &&  “ (CheapestPairPrefix original_odd original_even count cheapest_pair ) ”
  &&  emp
).

Definition maximum_candies_entail_wit_3_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair 1 (2 * (budget ÷ cheapest_pair ) ) )
.

Definition maximum_candies_entail_wit_3_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  ((2 * (budget ÷ cheapest_pair ) ) <= budget)
.

Definition maximum_candies_entail_wit_3_split_goal_3 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (0 <= (2 * (budget ÷ cheapest_pair ) ))
.

Definition maximum_candies_entail_wit_3_split_goal_4 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (0 = (sum (((@sublist Z) (0) ((1 - 1 )) (sorted)))))
.

Definition maximum_candies_entail_wit_3_split_goal_5 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )
.

Definition maximum_candies_entail_wit_3_split_goal_6 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )
.

Definition maximum_candies_entail_wit_3_split_goal_7 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z) (sorted: (@list Z))  (PreH1 : (((@Zlength Z) (original_odd)) = 100000)) (PreH2 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH3 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH4 : forall (index : Z), ((((0 <= index) /\ (index < 100000)) /\ ((index < 0) \/ (count <= index))) -> (((@Znth Z) (index) (sorted) (0)) = ((@Znth Z) (index) (original_odd) (0))))) (PreH5 : (kind >= count)) (PreH6 : (1 <= count)) (PreH7 : (count <= 100000)) (PreH8 : (1 <= budget)) (PreH9 : (budget <= 1000000000000000000)) (PreH10 : (0 <= kind)) (PreH11 : (kind <= count)) (PreH12 : (2 <= cheapest_pair)) (PreH13 : (cheapest_pair <= 2000000000)) (PreH14 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (CheapestPairPrefix original_odd original_even count cheapest_pair )
.

Definition maximum_candies_entail_wit_4_1 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (sorted_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (1 <= (singles + 1 )) ”
  &&  “ ((singles + 1 ) <= (count + 1 )) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even count cheapest_pair ) ”
  &&  “ (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (0 <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= 100000000000000) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) = (sum (((@sublist Z) (0) (((singles + 1 ) - 1 )) (sorted_2))))) ”
  &&  “ (0 <= (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) )) ”
  &&  “ ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= budget) ”
  &&  “ (PrefixBest ((@sublist Z) (0) (count) (sorted_2)) budget cheapest_pair (singles + 1 ) (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) ) ”
  &&  (IntArray.full odd_prices 100000 sorted_2 )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  TT && emp 
|--
  “ (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair (singles + 1 ) (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) ) ”
  &&  “ ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= budget) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) = (sum (((@sublist Z) (0) (((singles + 1 ) - 1 )) (sorted))))) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= 100000000000000) ”
  &&  “ (0 <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
  &&  emp
).

Definition maximum_candies_entail_wit_4_1_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair (singles + 1 ) (singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) )
.

Definition maximum_candies_entail_wit_4_1_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= budget)
.

Definition maximum_candies_entail_wit_4_1_split_goal_3 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) = (sum (((@sublist Z) (0) (((singles + 1 ) - 1 )) (sorted)))))
.

Definition maximum_candies_entail_wit_4_1_split_goal_4 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= 100000000000000)
.

Definition maximum_candies_entail_wit_4_1_split_goal_5 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) > answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (0 <= (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
.

Definition maximum_candies_entail_wit_4_2 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (sorted_2: (@list Z))  (buffer_2: (@list Z)) ,
  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (1 <= (singles + 1 )) ”
  &&  “ ((singles + 1 ) <= (count + 1 )) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even count cheapest_pair ) ”
  &&  “ (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted_2)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (0 <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= 100000000000000) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) = (sum (((@sublist Z) (0) (((singles + 1 ) - 1 )) (sorted_2))))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= budget) ”
  &&  “ (PrefixBest ((@sublist Z) (0) (count) (sorted_2)) budget cheapest_pair (singles + 1 ) answer ) ”
  &&  (IntArray.full odd_prices 100000 sorted_2 )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  TT && emp 
|--
  “ (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair (singles + 1 ) answer ) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) = (sum (((@sublist Z) (0) (((singles + 1 ) - 1 )) (sorted))))) ”
  &&  “ ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= 100000000000000) ”
  &&  “ (0 <= (prefix_cost + (Znth (singles - 1 ) sorted 0) )) ”
  &&  emp
).

Definition maximum_candies_entail_wit_4_2_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair (singles + 1 ) answer )
.

Definition maximum_candies_entail_wit_4_2_split_goal_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) = (sum (((@sublist Z) (0) (((singles + 1 ) - 1 )) (sorted)))))
.

Definition maximum_candies_entail_wit_4_2_split_goal_3 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= 100000000000000)
.

Definition maximum_candies_entail_wit_4_2_split_goal_4 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((singles + (2 * ((budget - (prefix_cost + (Znth (singles - 1 ) sorted 0) ) ) ÷ cheapest_pair ) ) ) <= answer)) (PreH2 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) <= budget)) (PreH3 : (singles <= count)) (PreH4 : (1 <= count)) (PreH5 : (count <= 100000)) (PreH6 : (1 <= budget)) (PreH7 : (budget <= 1000000000000000000)) (PreH8 : (1 <= singles)) (PreH9 : (singles <= (count + 1 ))) (PreH10 : (2 <= cheapest_pair)) (PreH11 : (cheapest_pair <= 2000000000)) (PreH12 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH13 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH19 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH21 : (0 <= prefix_cost)) (PreH22 : (prefix_cost <= 100000000000000)) (PreH23 : (prefix_cost <= budget)) (PreH24 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH25 : (0 <= answer)) (PreH26 : (answer <= budget)) (PreH27 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (0 <= (prefix_cost + (Znth (singles - 1 ) sorted 0) ))
.

Definition maximum_candies_return_wit_1 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (after_odd: (@list Z))  (buffer_2: (@list Z)) ,
  “ (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget answer ) ”
  &&  (IntArray.full odd_prices 100000 after_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  TT && emp 
|--
  “ (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget answer ) ”
  &&  emp
).

Definition maximum_candies_return_wit_1_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles > count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget answer )
.

Definition maximum_candies_return_wit_2 :=
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) > budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  EX (after_odd: (@list Z))  (buffer_2: (@list Z)) ,
  “ (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget answer ) ”
  &&  (IntArray.full odd_prices 100000 after_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer_2 )
) \/
(
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) > budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  TT && emp 
|--
  “ (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget answer ) ”
  &&  emp
).

Definition maximum_candies_return_wit_2_split_goal_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (count: Z) (budget: Z) (sorted: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : ((prefix_cost + (Znth (singles - 1 ) sorted 0) ) > budget)) (PreH2 : (singles <= count)) (PreH3 : (1 <= count)) (PreH4 : (count <= 100000)) (PreH5 : (1 <= budget)) (PreH6 : (budget <= 1000000000000000000)) (PreH7 : (1 <= singles)) (PreH8 : (singles <= (count + 1 ))) (PreH9 : (2 <= cheapest_pair)) (PreH10 : (cheapest_pair <= 2000000000)) (PreH11 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH12 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH16 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH18 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH20 : (0 <= prefix_cost)) (PreH21 : (prefix_cost <= 100000000000000)) (PreH22 : (prefix_cost <= budget)) (PreH23 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH24 : (0 <= answer)) (PreH25 : (answer <= budget)) (PreH26 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (MaximumAffordableCandyCount ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (original_even)) budget answer )
.

Definition maximum_candies_partial_solve_wit_1 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (kind < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (0 <= kind) ”
  &&  “ (kind <= count) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even kind cheapest_pair ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (((odd_prices + (kind * sizeof(INT)))) # Int  |-> (Znth kind original_odd 0))
  **  (IntArray.missing_i odd_prices kind 0 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
.

Definition maximum_candies_partial_solve_wit_2 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind < count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (kind < count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (0 <= kind) ”
  &&  “ (kind <= count) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even kind cheapest_pair ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (((even_prices + (kind * sizeof(INT)))) # Int  |-> (Znth kind original_even 0))
  **  (IntArray.missing_i even_prices kind 0 100000 original_even )
  **  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full scratch 100000 initial_buffer )
.

Definition maximum_candies_partial_solve_wit_3 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (initial_buffer: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (kind: Z) (cheapest_pair: Z)  (PreH1 : (kind >= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (0 <= kind)) (PreH7 : (kind <= count)) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even kind cheapest_pair )) (PreH11 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH12 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )),
  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 initial_buffer )
|--
  “ (0 <= 0) ”
  &&  “ (0 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (kind >= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (0 <= kind) ”
  &&  “ (kind <= count) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even kind cheapest_pair ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  (IntArray.full odd_prices 100000 original_odd )
  **  (IntArray.full scratch 100000 initial_buffer )
  **  (IntArray.full even_prices 100000 original_even )
.

Definition maximum_candies_partial_solve_wit_4 :=
forall (original_odd: (@list Z)) (original_even: (@list Z)) (odd_prices: Z) (even_prices: Z) (scratch: Z) (count: Z) (budget: Z) (sorted: (@list Z)) (buffer: (@list Z)) (singles: Z) (cheapest_pair: Z) (prefix_cost: Z) (answer: Z)  (PreH1 : (singles <= count)) (PreH2 : (1 <= count)) (PreH3 : (count <= 100000)) (PreH4 : (1 <= budget)) (PreH5 : (budget <= 1000000000000000000)) (PreH6 : (1 <= singles)) (PreH7 : (singles <= (count + 1 ))) (PreH8 : (2 <= cheapest_pair)) (PreH9 : (cheapest_pair <= 2000000000)) (PreH10 : (CheapestPairPrefix original_odd original_even count cheapest_pair )) (PreH11 : (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) )) (PreH12 : (increasing ((@sublist Z) (0) (count) (sorted)) )) (PreH13 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) )) (PreH14 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) )) (PreH15 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH16 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) )) (PreH17 : (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) )) (PreH18 : (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) )) (PreH19 : (0 <= prefix_cost)) (PreH20 : (prefix_cost <= 100000000000000)) (PreH21 : (prefix_cost <= budget)) (PreH22 : (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted)))))) (PreH23 : (0 <= answer)) (PreH24 : (answer <= budget)) (PreH25 : (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer )),
  (IntArray.full odd_prices 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
|--
  “ (singles <= count) ”
  &&  “ (1 <= count) ”
  &&  “ (count <= 100000) ”
  &&  “ (1 <= budget) ”
  &&  “ (budget <= 1000000000000000000) ”
  &&  “ (1 <= singles) ”
  &&  “ (singles <= (count + 1 )) ”
  &&  “ (2 <= cheapest_pair) ”
  &&  “ (cheapest_pair <= 2000000000) ”
  &&  “ (CheapestPairPrefix original_odd original_even count cheapest_pair ) ”
  &&  “ (Permutation ((@sublist Z) (0) (count) (original_odd)) ((@sublist Z) (0) (count) (sorted)) ) ”
  &&  “ (increasing ((@sublist Z) (0) (count) (sorted)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (sorted)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (sorted)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_odd)) ) ”
  &&  “ (Forall (Z.le (1)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (Forall (Z.ge (1000000000)) ((@sublist Z) (0) (count) (original_even)) ) ”
  &&  “ (0 <= prefix_cost) ”
  &&  “ (prefix_cost <= 100000000000000) ”
  &&  “ (prefix_cost <= budget) ”
  &&  “ (prefix_cost = (sum (((@sublist Z) (0) ((singles - 1 )) (sorted))))) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= budget) ”
  &&  “ (PrefixBest ((@sublist Z) (0) (count) (sorted)) budget cheapest_pair singles answer ) ”
  &&  (((odd_prices + ((singles - 1 ) * sizeof(INT)))) # Int  |-> (Znth (singles - 1 ) sorted 0))
  **  (IntArray.missing_i odd_prices (singles - 1 ) 0 100000 sorted )
  **  (IntArray.full even_prices 100000 original_even )
  **  (IntArray.full scratch 100000 buffer )
.

Module Type VC_Correct.


Axiom proof_of_sort_prices_safety_wit_1 : sort_prices_safety_wit_1.
Axiom proof_of_sort_prices_safety_wit_2 : sort_prices_safety_wit_2.
Axiom proof_of_sort_prices_safety_wit_3 : sort_prices_safety_wit_3.
Axiom proof_of_sort_prices_safety_wit_4 : sort_prices_safety_wit_4.
Axiom proof_of_sort_prices_safety_wit_5 : sort_prices_safety_wit_5.
Axiom proof_of_sort_prices_safety_wit_6 : sort_prices_safety_wit_6.
Axiom proof_of_sort_prices_safety_wit_7 : sort_prices_safety_wit_7.
Axiom proof_of_sort_prices_safety_wit_8 : sort_prices_safety_wit_8.
Axiom proof_of_sort_prices_safety_wit_9 : sort_prices_safety_wit_9.
Axiom proof_of_sort_prices_safety_wit_10 : sort_prices_safety_wit_10.
Axiom proof_of_sort_prices_safety_wit_11 : sort_prices_safety_wit_11.
Axiom proof_of_sort_prices_safety_wit_12 : sort_prices_safety_wit_12.
Axiom proof_of_sort_prices_safety_wit_13 : sort_prices_safety_wit_13.
Axiom proof_of_sort_prices_safety_wit_14 : sort_prices_safety_wit_14.
Axiom proof_of_sort_prices_safety_wit_15 : sort_prices_safety_wit_15.
Axiom proof_of_sort_prices_safety_wit_16 : sort_prices_safety_wit_16.
Axiom proof_of_sort_prices_safety_wit_17 : sort_prices_safety_wit_17.
Axiom proof_of_sort_prices_safety_wit_18 : sort_prices_safety_wit_18.
Axiom proof_of_sort_prices_safety_wit_19 : sort_prices_safety_wit_19.
Axiom proof_of_sort_prices_safety_wit_20 : sort_prices_safety_wit_20.
Axiom proof_of_sort_prices_safety_wit_21 : sort_prices_safety_wit_21.
Axiom proof_of_sort_prices_safety_wit_22 : sort_prices_safety_wit_22.
Axiom proof_of_sort_prices_safety_wit_23 : sort_prices_safety_wit_23.
Axiom proof_of_sort_prices_safety_wit_24 : sort_prices_safety_wit_24.
Axiom proof_of_sort_prices_entail_wit_1 : sort_prices_entail_wit_1.
Axiom proof_of_sort_prices_entail_wit_2_1 : sort_prices_entail_wit_2_1.
Axiom proof_of_sort_prices_entail_wit_2_2 : sort_prices_entail_wit_2_2.
Axiom proof_of_sort_prices_entail_wit_2_3 : sort_prices_entail_wit_2_3.
Axiom proof_of_sort_prices_entail_wit_2_4 : sort_prices_entail_wit_2_4.
Axiom proof_of_sort_prices_entail_wit_3 : sort_prices_entail_wit_3.
Axiom proof_of_sort_prices_entail_wit_4 : sort_prices_entail_wit_4.
Axiom proof_of_sort_prices_return_wit_1 : sort_prices_return_wit_1.
Axiom proof_of_sort_prices_return_wit_2 : sort_prices_return_wit_2.
Axiom proof_of_sort_prices_partial_solve_wit_1_pure : sort_prices_partial_solve_wit_1_pure.
Axiom proof_of_sort_prices_partial_solve_wit_1 : sort_prices_partial_solve_wit_1.
Axiom proof_of_sort_prices_partial_solve_wit_2_pure : sort_prices_partial_solve_wit_2_pure.
Axiom proof_of_sort_prices_partial_solve_wit_2 : sort_prices_partial_solve_wit_2.
Axiom proof_of_sort_prices_partial_solve_wit_3 : sort_prices_partial_solve_wit_3.
Axiom proof_of_sort_prices_partial_solve_wit_4 : sort_prices_partial_solve_wit_4.
Axiom proof_of_sort_prices_partial_solve_wit_5 : sort_prices_partial_solve_wit_5.
Axiom proof_of_sort_prices_partial_solve_wit_6 : sort_prices_partial_solve_wit_6.
Axiom proof_of_sort_prices_partial_solve_wit_7 : sort_prices_partial_solve_wit_7.
Axiom proof_of_sort_prices_partial_solve_wit_8 : sort_prices_partial_solve_wit_8.
Axiom proof_of_sort_prices_partial_solve_wit_9 : sort_prices_partial_solve_wit_9.
Axiom proof_of_sort_prices_partial_solve_wit_10 : sort_prices_partial_solve_wit_10.
Axiom proof_of_sort_prices_partial_solve_wit_11 : sort_prices_partial_solve_wit_11.
Axiom proof_of_sort_prices_partial_solve_wit_12 : sort_prices_partial_solve_wit_12.
Axiom proof_of_sort_prices_partial_solve_wit_13 : sort_prices_partial_solve_wit_13.
Axiom proof_of_sort_prices_partial_solve_wit_14 : sort_prices_partial_solve_wit_14.
Axiom proof_of_maximum_candies_safety_wit_1 : maximum_candies_safety_wit_1.
Axiom proof_of_maximum_candies_safety_wit_2 : maximum_candies_safety_wit_2.
Axiom proof_of_maximum_candies_safety_wit_3 : maximum_candies_safety_wit_3.
Axiom proof_of_maximum_candies_safety_wit_4 : maximum_candies_safety_wit_4.
Axiom proof_of_maximum_candies_safety_wit_5 : maximum_candies_safety_wit_5.
Axiom proof_of_maximum_candies_safety_wit_6 : maximum_candies_safety_wit_6.
Axiom proof_of_maximum_candies_safety_wit_7 : maximum_candies_safety_wit_7.
Axiom proof_of_maximum_candies_safety_wit_8 : maximum_candies_safety_wit_8.
Axiom proof_of_maximum_candies_safety_wit_9 : maximum_candies_safety_wit_9.
Axiom proof_of_maximum_candies_safety_wit_10 : maximum_candies_safety_wit_10.
Axiom proof_of_maximum_candies_safety_wit_11 : maximum_candies_safety_wit_11.
Axiom proof_of_maximum_candies_safety_wit_12 : maximum_candies_safety_wit_12.
Axiom proof_of_maximum_candies_safety_wit_13 : maximum_candies_safety_wit_13.
Axiom proof_of_maximum_candies_safety_wit_14 : maximum_candies_safety_wit_14.
Axiom proof_of_maximum_candies_safety_wit_15 : maximum_candies_safety_wit_15.
Axiom proof_of_maximum_candies_safety_wit_16 : maximum_candies_safety_wit_16.
Axiom proof_of_maximum_candies_safety_wit_17 : maximum_candies_safety_wit_17.
Axiom proof_of_maximum_candies_safety_wit_18 : maximum_candies_safety_wit_18.
Axiom proof_of_maximum_candies_safety_wit_19 : maximum_candies_safety_wit_19.
Axiom proof_of_maximum_candies_safety_wit_20 : maximum_candies_safety_wit_20.
Axiom proof_of_maximum_candies_safety_wit_21 : maximum_candies_safety_wit_21.
Axiom proof_of_maximum_candies_safety_wit_22 : maximum_candies_safety_wit_22.
Axiom proof_of_maximum_candies_safety_wit_23 : maximum_candies_safety_wit_23.
Axiom proof_of_maximum_candies_safety_wit_24 : maximum_candies_safety_wit_24.
Axiom proof_of_maximum_candies_safety_wit_25 : maximum_candies_safety_wit_25.
Axiom proof_of_maximum_candies_entail_wit_1 : maximum_candies_entail_wit_1.
Axiom proof_of_maximum_candies_entail_wit_2_1 : maximum_candies_entail_wit_2_1.
Axiom proof_of_maximum_candies_entail_wit_2_2 : maximum_candies_entail_wit_2_2.
Axiom proof_of_maximum_candies_entail_wit_3 : maximum_candies_entail_wit_3.
Axiom proof_of_maximum_candies_entail_wit_4_1 : maximum_candies_entail_wit_4_1.
Axiom proof_of_maximum_candies_entail_wit_4_2 : maximum_candies_entail_wit_4_2.
Axiom proof_of_maximum_candies_return_wit_1 : maximum_candies_return_wit_1.
Axiom proof_of_maximum_candies_return_wit_2 : maximum_candies_return_wit_2.
Axiom proof_of_maximum_candies_partial_solve_wit_1 : maximum_candies_partial_solve_wit_1.
Axiom proof_of_maximum_candies_partial_solve_wit_2 : maximum_candies_partial_solve_wit_2.
Axiom proof_of_maximum_candies_partial_solve_wit_3 : maximum_candies_partial_solve_wit_3.
Axiom proof_of_maximum_candies_partial_solve_wit_4 : maximum_candies_partial_solve_wit_4.

End VC_Correct.
