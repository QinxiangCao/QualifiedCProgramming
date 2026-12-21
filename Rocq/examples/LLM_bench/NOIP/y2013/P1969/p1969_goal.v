From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import p1969_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import int_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import int_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import uint_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import uint_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import array_shape_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import array_shape_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2013.P1969 Require Import p1969_c_program_spec.
Import p1969_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2013.P1969.p1969_lib.
Local Open Scope sac_scope.

(*----- Function minimum_build_operations -----*)

Definition minimum_build_operations_safety_wit_1 :=
forall (values: (@list Z)) (width: Z) (heights: Z)  (PreH1 : (p1969_input width values )),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  (IntArray.full heights width values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_build_operations_safety_wit_2 :=
forall (values: (@list Z)) (width: Z) (heights: Z)  (PreH1 : (p1969_input width values )),
  ((( &( "previous_height" ) )) # Int  |->_)
  **  ((( &( "index" ) )) # Int  |-> 0)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  (IntArray.full heights width values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_build_operations_safety_wit_3 :=
forall (values: (@list Z)) (width: Z) (heights: Z)  (PreH1 : (p1969_input width values )),
  ((( &( "operations" ) )) # Int  |->_)
  **  ((( &( "previous_height" ) )) # Int  |-> 0)
  **  ((( &( "index" ) )) # Int  |-> 0)
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  (IntArray.full heights width values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_build_operations_safety_wit_4 :=
(
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> previous_height)
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ ((operations + ((Znth index values 0) - previous_height ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (operations + ((Znth index values 0) - previous_height ) )) ”
) \/
(
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> previous_height)
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ ((operations + ((Znth index values 0) - previous_height ) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (operations + ((Znth index values 0) - previous_height ) )) ”
).

Definition minimum_build_operations_safety_wit_4_split_goal_1 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> previous_height)
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ ((operations + ((Znth index values 0) - previous_height ) ) <= INT_MAX) ”
.

Definition minimum_build_operations_safety_wit_4_split_goal_2 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> previous_height)
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ ((INT_MIN) <= (operations + ((Znth index values 0) - previous_height ) )) ”
.

Definition minimum_build_operations_safety_wit_5 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> previous_height)
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ (((Znth index values 0) - previous_height ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth index values 0) - previous_height )) ”
.

Definition minimum_build_operations_safety_wit_6 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "operations" ) )) # Int  |-> (operations + ((Znth index values 0) - previous_height ) ))
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition minimum_build_operations_safety_wit_7 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "operations" ) )) # Int  |-> (operations + ((Znth index values 0) - previous_height ) ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_build_operations_safety_wit_8 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition minimum_build_operations_safety_wit_9 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
  **  ((( &( "current_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "width" ) )) # Int  |-> width)
  **  ((( &( "heights" ) )) # Ptr  |-> heights)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  ((( &( "previous_height" ) )) # Int  |-> (Znth index values 0))
  **  ((( &( "operations" ) )) # Int  |-> operations)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_build_operations_entail_wit_1 :=
(
forall (values: (@list Z)) (width: Z) (heights: Z)  (PreH1 : (p1969_input width values )),
  (IntArray.full heights width values )
|--
  “ (p1969_input width values ) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 100000) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= width) ”
  &&  “ (0 = (p1969_previous (values) (0))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10000) ”
  &&  “ (0 = (p1969_prefix_cost (values) (0))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (0 * 10000 )) ”
  &&  “ (p1969_input width values ) ”
  &&  (IntArray.full heights width values )
) \/
(
forall (values: (@list Z)) (width: Z)  (PreH1 : (p1969_input width values )),
  TT && emp 
|--
  “ (0 = (p1969_prefix_cost (values) (0))) ”
  &&  “ (0 = (p1969_previous (values) (0))) ”
  &&  “ (0 <= width) ”
  &&  “ (width <= 100000) ”
  &&  “ (1 <= width) ”
  &&  emp
).

Definition minimum_build_operations_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (width: Z)  (PreH1 : (p1969_input width values )),
  (0 = (p1969_prefix_cost (values) (0)))
.

Definition minimum_build_operations_entail_wit_1_split_goal_2 :=
forall (values: (@list Z)) (width: Z)  (PreH1 : (p1969_input width values )),
  (0 = (p1969_previous (values) (0)))
.

Definition minimum_build_operations_entail_wit_1_split_goal_3 :=
forall (values: (@list Z)) (width: Z)  (PreH1 : (p1969_input width values )),
  (0 <= width)
.

Definition minimum_build_operations_entail_wit_1_split_goal_4 :=
forall (values: (@list Z)) (width: Z)  (PreH1 : (p1969_input width values )),
  (width <= 100000)
.

Definition minimum_build_operations_entail_wit_1_split_goal_5 :=
forall (values: (@list Z)) (width: Z)  (PreH1 : (p1969_input width values )),
  (1 <= width)
.

Definition minimum_build_operations_entail_wit_2_1 :=
(
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
|--
  “ (p1969_input width values ) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 100000) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= width) ”
  &&  “ ((Znth index values 0) = (p1969_previous (values) ((index + 1 )))) ”
  &&  “ (0 <= (Znth index values 0)) ”
  &&  “ ((Znth index values 0) <= 10000) ”
  &&  “ ((operations + ((Znth index values 0) - previous_height ) ) = (p1969_prefix_cost (values) ((index + 1 )))) ”
  &&  “ (0 <= (operations + ((Znth index values 0) - previous_height ) )) ”
  &&  “ ((operations + ((Znth index values 0) - previous_height ) ) <= ((index + 1 ) * 10000 )) ”
  &&  “ (p1969_input width values ) ”
  &&  (IntArray.full heights width values )
) \/
(
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  TT && emp 
|--
  “ ((operations + ((Znth index values 0) - previous_height ) ) <= ((index + 1 ) * 10000 )) ”
  &&  “ ((operations + ((Znth index values 0) - previous_height ) ) = (p1969_prefix_cost (values) ((index + 1 )))) ”
  &&  “ ((Znth index values 0) <= 10000) ”
  &&  “ ((Znth index values 0) = (p1969_previous (values) ((index + 1 )))) ”
  &&  emp
).

Definition minimum_build_operations_entail_wit_2_1_split_goal_1 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  ((operations + ((Znth index values 0) - previous_height ) ) <= ((index + 1 ) * 10000 ))
.

Definition minimum_build_operations_entail_wit_2_1_split_goal_2 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  ((operations + ((Znth index values 0) - previous_height ) ) = (p1969_prefix_cost (values) ((index + 1 ))))
.

Definition minimum_build_operations_entail_wit_2_1_split_goal_3 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  ((Znth index values 0) <= 10000)
.

Definition minimum_build_operations_entail_wit_2_1_split_goal_4 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) > previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  ((Znth index values 0) = (p1969_previous (values) ((index + 1 ))))
.

Definition minimum_build_operations_entail_wit_2_2 :=
(
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (IntArray.full heights width values )
|--
  “ (p1969_input width values ) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 100000) ”
  &&  “ (0 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= width) ”
  &&  “ ((Znth index values 0) = (p1969_previous (values) ((index + 1 )))) ”
  &&  “ (0 <= (Znth index values 0)) ”
  &&  “ ((Znth index values 0) <= 10000) ”
  &&  “ (operations = (p1969_prefix_cost (values) ((index + 1 )))) ”
  &&  “ (0 <= operations) ”
  &&  “ (operations <= ((index + 1 ) * 10000 )) ”
  &&  “ (p1969_input width values ) ”
  &&  (IntArray.full heights width values )
) \/
(
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  TT && emp 
|--
  “ (operations = (p1969_prefix_cost (values) ((index + 1 )))) ”
  &&  “ (0 <= (Znth index values 0)) ”
  &&  “ ((Znth index values 0) = (p1969_previous (values) ((index + 1 )))) ”
  &&  emp
).

Definition minimum_build_operations_entail_wit_2_2_split_goal_1 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (operations = (p1969_prefix_cost (values) ((index + 1 ))))
.

Definition minimum_build_operations_entail_wit_2_2_split_goal_2 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  (0 <= (Znth index values 0))
.

Definition minimum_build_operations_entail_wit_2_2_split_goal_3 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : ((Znth index values 0) <= previous_height)) (PreH2 : (index < width)) (PreH3 : (p1969_input width values )) (PreH4 : (1 <= width)) (PreH5 : (width <= 100000)) (PreH6 : (0 <= index)) (PreH7 : (index <= width)) (PreH8 : (previous_height = (p1969_previous (values) (index)))) (PreH9 : (0 <= previous_height)) (PreH10 : (previous_height <= 10000)) (PreH11 : (operations = (p1969_prefix_cost (values) (index)))) (PreH12 : (0 <= operations)) (PreH13 : (operations <= (index * 10000 ))) (PreH14 : (p1969_input width values )),
  ((Znth index values 0) = (p1969_previous (values) ((index + 1 ))))
.

Definition minimum_build_operations_return_wit_1 :=
(
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : (index >= width)) (PreH2 : (p1969_input width values )) (PreH3 : (1 <= width)) (PreH4 : (width <= 100000)) (PreH5 : (0 <= index)) (PreH6 : (index <= width)) (PreH7 : (previous_height = (p1969_previous (values) (index)))) (PreH8 : (0 <= previous_height)) (PreH9 : (previous_height <= 10000)) (PreH10 : (operations = (p1969_prefix_cost (values) (index)))) (PreH11 : (0 <= operations)) (PreH12 : (operations <= (index * 10000 ))) (PreH13 : (p1969_input width values )),
  (IntArray.full heights width values )
|--
  “ (p1969_spec values operations ) ”
  &&  “ (operations = (p1969_prefix_cost (values) (width))) ”
  &&  “ (0 <= operations) ”
  &&  “ (operations <= 1000000000) ”
  &&  (IntArray.full heights width values )
) \/
(
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : (index >= width)) (PreH2 : (p1969_input width values )) (PreH3 : (1 <= width)) (PreH4 : (width <= 100000)) (PreH5 : (0 <= index)) (PreH6 : (index <= width)) (PreH7 : (previous_height = (p1969_previous (values) (index)))) (PreH8 : (0 <= previous_height)) (PreH9 : (previous_height <= 10000)) (PreH10 : (operations = (p1969_prefix_cost (values) (index)))) (PreH11 : (0 <= operations)) (PreH12 : (operations <= (index * 10000 ))) (PreH13 : (p1969_input width values )),
  TT && emp 
|--
  “ (operations = (p1969_prefix_cost (values) (width))) ”
  &&  “ (p1969_spec values operations ) ”
  &&  emp
).

Definition minimum_build_operations_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : (index >= width)) (PreH2 : (p1969_input width values )) (PreH3 : (1 <= width)) (PreH4 : (width <= 100000)) (PreH5 : (0 <= index)) (PreH6 : (index <= width)) (PreH7 : (previous_height = (p1969_previous (values) (index)))) (PreH8 : (0 <= previous_height)) (PreH9 : (previous_height <= 10000)) (PreH10 : (operations = (p1969_prefix_cost (values) (index)))) (PreH11 : (0 <= operations)) (PreH12 : (operations <= (index * 10000 ))) (PreH13 : (p1969_input width values )),
  (operations = (p1969_prefix_cost (values) (width)))
.

Definition minimum_build_operations_return_wit_1_split_goal_2 :=
forall (values: (@list Z)) (width: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : (index >= width)) (PreH2 : (p1969_input width values )) (PreH3 : (1 <= width)) (PreH4 : (width <= 100000)) (PreH5 : (0 <= index)) (PreH6 : (index <= width)) (PreH7 : (previous_height = (p1969_previous (values) (index)))) (PreH8 : (0 <= previous_height)) (PreH9 : (previous_height <= 10000)) (PreH10 : (operations = (p1969_prefix_cost (values) (index)))) (PreH11 : (0 <= operations)) (PreH12 : (operations <= (index * 10000 ))) (PreH13 : (p1969_input width values )),
  (p1969_spec values operations )
.

Definition minimum_build_operations_partial_solve_wit_1 :=
forall (values: (@list Z)) (width: Z) (heights: Z) (index: Z) (previous_height: Z) (operations: Z)  (PreH1 : (index < width)) (PreH2 : (p1969_input width values )) (PreH3 : (1 <= width)) (PreH4 : (width <= 100000)) (PreH5 : (0 <= index)) (PreH6 : (index <= width)) (PreH7 : (previous_height = (p1969_previous (values) (index)))) (PreH8 : (0 <= previous_height)) (PreH9 : (previous_height <= 10000)) (PreH10 : (operations = (p1969_prefix_cost (values) (index)))) (PreH11 : (0 <= operations)) (PreH12 : (operations <= (index * 10000 ))) (PreH13 : (p1969_input width values )),
  (IntArray.full heights width values )
|--
  “ (index < width) ”
  &&  “ (p1969_input width values ) ”
  &&  “ (1 <= width) ”
  &&  “ (width <= 100000) ”
  &&  “ (0 <= index) ”
  &&  “ (index <= width) ”
  &&  “ (previous_height = (p1969_previous (values) (index))) ”
  &&  “ (0 <= previous_height) ”
  &&  “ (previous_height <= 10000) ”
  &&  “ (operations = (p1969_prefix_cost (values) (index))) ”
  &&  “ (0 <= operations) ”
  &&  “ (operations <= (index * 10000 )) ”
  &&  “ (p1969_input width values ) ”
  &&  (((heights + (index * sizeof(INT)))) # Int  |-> (Znth index values 0))
  **  (IntArray.missing_i heights index 0 width values )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_minimum_build_operations_safety_wit_1 : minimum_build_operations_safety_wit_1.
Axiom proof_of_minimum_build_operations_safety_wit_2 : minimum_build_operations_safety_wit_2.
Axiom proof_of_minimum_build_operations_safety_wit_3 : minimum_build_operations_safety_wit_3.
Axiom proof_of_minimum_build_operations_safety_wit_4 : minimum_build_operations_safety_wit_4.
Axiom proof_of_minimum_build_operations_safety_wit_5 : minimum_build_operations_safety_wit_5.
Axiom proof_of_minimum_build_operations_safety_wit_6 : minimum_build_operations_safety_wit_6.
Axiom proof_of_minimum_build_operations_safety_wit_7 : minimum_build_operations_safety_wit_7.
Axiom proof_of_minimum_build_operations_safety_wit_8 : minimum_build_operations_safety_wit_8.
Axiom proof_of_minimum_build_operations_safety_wit_9 : minimum_build_operations_safety_wit_9.
Axiom proof_of_minimum_build_operations_entail_wit_1 : minimum_build_operations_entail_wit_1.
Axiom proof_of_minimum_build_operations_entail_wit_2_1 : minimum_build_operations_entail_wit_2_1.
Axiom proof_of_minimum_build_operations_entail_wit_2_2 : minimum_build_operations_entail_wit_2_2.
Axiom proof_of_minimum_build_operations_return_wit_1 : minimum_build_operations_return_wit_1.
Axiom proof_of_minimum_build_operations_partial_solve_wit_1 : minimum_build_operations_partial_solve_wit_1.

End VC_Correct.
