From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import p3952_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import int_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import int_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import uint_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import uint_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import undef_uint_array_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import undef_uint_array_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import array_shape_strategy_goal.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import array_shape_strategy_proof.
From SimpleC.EE.LLM_bench.NOIP.y2017.P3952 Require Import p3952_c_program_spec.
Import p3952_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2017.P3952.p3952_lib.
Local Open Scope sac_scope.

(*----- Function active_variable -----*)

Definition active_variable_safety_wit_1 :=
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (0 <= depth)) (PreH4 : (depth <= capacity)),
  ((( &( "scanned" ) )) # Int  |->_)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  (IntArray.full stack_vars capacity values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition active_variable_safety_wit_2 :=
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) = key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition active_variable_safety_wit_3 :=
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) <> key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
|--
  “ ((scanned + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (scanned + 1 )) ”
.

Definition active_variable_safety_wit_4 :=
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) <> key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition active_variable_safety_wit_5 :=
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : (scanned >= depth)) (PreH2 : (1 <= capacity)) (PreH3 : (capacity <= 100)) (PreH4 : (0 <= depth)) (PreH5 : (depth <= capacity)) (PreH6 : (0 <= scanned)) (PreH7 : (scanned <= depth)) (PreH8 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 100)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= capacity)),
  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "capacity" ) )) # Int  |-> capacity)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "key" ) )) # Int  |-> key)
  **  ((( &( "scanned" ) )) # Int  |-> scanned)
  **  (IntArray.full stack_vars capacity values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition active_variable_entail_wit_1 :=
(
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (0 <= depth)) (PreH4 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
|--
  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= depth) ”
  &&  “ ((p3952_contains (values) (0) (key)) = 0) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  (IntArray.full stack_vars capacity values )
) \/
(
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (0 <= depth)) (PreH4 : (depth <= capacity)),
  TT && emp 
|--
  “ ((p3952_contains (values) (0) (key)) = 0) ”
  &&  emp
).

Definition active_variable_entail_wit_1_split_goal_1 :=
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z)  (PreH1 : (1 <= capacity)) (PreH2 : (capacity <= 100)) (PreH3 : (0 <= depth)) (PreH4 : (depth <= capacity)),
  ((p3952_contains (values) (0) (key)) = 0)
.

Definition active_variable_entail_wit_2 :=
(
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) <> key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
|--
  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  “ (0 <= (scanned + 1 )) ”
  &&  “ ((scanned + 1 ) <= depth) ”
  &&  “ ((p3952_contains (values) ((scanned + 1 )) (key)) = 0) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  (IntArray.full stack_vars capacity values )
) \/
(
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) <> key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  TT && emp 
|--
  “ ((p3952_contains (values) ((scanned + 1 )) (key)) = 0) ”
  &&  emp
).

Definition active_variable_entail_wit_2_split_goal_1 :=
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) <> key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  ((p3952_contains (values) ((scanned + 1 )) (key)) = 0)
.

Definition active_variable_return_wit_1 :=
(
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : (scanned >= depth)) (PreH2 : (1 <= capacity)) (PreH3 : (capacity <= 100)) (PreH4 : (0 <= depth)) (PreH5 : (depth <= capacity)) (PreH6 : (0 <= scanned)) (PreH7 : (scanned <= depth)) (PreH8 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 100)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
|--
  “ (0 = (p3952_contains (values) (depth) (key))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  (IntArray.full stack_vars capacity values )
) \/
(
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : (scanned >= depth)) (PreH2 : (1 <= capacity)) (PreH3 : (capacity <= 100)) (PreH4 : (0 <= depth)) (PreH5 : (depth <= capacity)) (PreH6 : (0 <= scanned)) (PreH7 : (scanned <= depth)) (PreH8 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 100)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= capacity)),
  TT && emp 
|--
  “ (0 = (p3952_contains (values) (depth) (key))) ”
  &&  emp
).

Definition active_variable_return_wit_1_split_goal_1 :=
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : (scanned >= depth)) (PreH2 : (1 <= capacity)) (PreH3 : (capacity <= 100)) (PreH4 : (0 <= depth)) (PreH5 : (depth <= capacity)) (PreH6 : (0 <= scanned)) (PreH7 : (scanned <= depth)) (PreH8 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 100)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= capacity)),
  (0 = (p3952_contains (values) (depth) (key)))
.

Definition active_variable_return_wit_2 :=
(
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) = key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
|--
  “ (1 = (p3952_contains (values) (depth) (key))) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  (IntArray.full stack_vars capacity values )
) \/
(
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) = key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  TT && emp 
|--
  “ (1 = (p3952_contains (values) (depth) (key))) ”
  &&  emp
).

Definition active_variable_return_wit_2_split_goal_1 :=
forall (values: (@list Z)) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : ((Znth scanned values 0) = key)) (PreH2 : (scanned < depth)) (PreH3 : (1 <= capacity)) (PreH4 : (capacity <= 100)) (PreH5 : (0 <= depth)) (PreH6 : (depth <= capacity)) (PreH7 : (0 <= scanned)) (PreH8 : (scanned <= depth)) (PreH9 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH10 : (1 <= capacity)) (PreH11 : (capacity <= 100)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= capacity)),
  (1 = (p3952_contains (values) (depth) (key)))
.

Definition active_variable_partial_solve_wit_1 :=
forall (values: (@list Z)) (stack_vars: Z) (capacity: Z) (depth: Z) (key: Z) (scanned: Z)  (PreH1 : (scanned < depth)) (PreH2 : (1 <= capacity)) (PreH3 : (capacity <= 100)) (PreH4 : (0 <= depth)) (PreH5 : (depth <= capacity)) (PreH6 : (0 <= scanned)) (PreH7 : (scanned <= depth)) (PreH8 : ((p3952_contains (values) (scanned) (key)) = 0)) (PreH9 : (1 <= capacity)) (PreH10 : (capacity <= 100)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= capacity)),
  (IntArray.full stack_vars capacity values )
|--
  “ (scanned < depth) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  “ (0 <= scanned) ”
  &&  “ (scanned <= depth) ”
  &&  “ ((p3952_contains (values) (scanned) (key)) = 0) ”
  &&  “ (1 <= capacity) ”
  &&  “ (capacity <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= capacity) ”
  &&  (((stack_vars + (scanned * sizeof(INT)))) # Int  |-> (Znth scanned values 0))
  **  (IntArray.missing_i stack_vars scanned 0 capacity values )
.

(*----- Function judge_complexity -----*)

Definition judge_complexity_safety_wit_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (initial_vars: (@list Z)) (initial_ranks: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  ((( &( "done" ) )) # Int  |->_)
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines initial_vars )
  **  (IntArray.full stack_ranks lines initial_ranks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (initial_vars: (@list Z)) (initial_ranks: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  ((( &( "depth" ) )) # Int  |->_)
  **  ((( &( "done" ) )) # Int  |-> 0)
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines initial_vars )
  **  (IntArray.full stack_ranks lines initial_ranks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_3 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (initial_vars: (@list Z)) (initial_ranks: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  ((( &( "maximum" ) )) # Int  |->_)
  **  ((( &( "depth" ) )) # Int  |-> 0)
  **  ((( &( "done" ) )) # Int  |-> 0)
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines initial_vars )
  **  (IntArray.full stack_ranks lines initial_ranks )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_4 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (done < lines)) (PreH2 : (p3952_input lines claimed vs ls hs )) (PreH3 : (1 <= lines)) (PreH4 : (lines <= 100)) (PreH5 : (0 <= done)) (PreH6 : (done <= lines)) (PreH7 : (0 <= depth)) (PreH8 : (depth <= done)) (PreH9 : (0 <= maximum)) (PreH10 : (maximum <= done)) (PreH11 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH12 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_5 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (done < lines)) (PreH2 : (p3952_input lines claimed vs ls hs )) (PreH3 : (1 <= lines)) (PreH4 : (lines <= 100)) (PreH5 : (0 <= done)) (PreH6 : (done <= lines)) (PreH7 : (0 <= depth)) (PreH8 : (depth <= done)) (PreH9 : (0 <= maximum)) (PreH10 : (maximum <= done)) (PreH11 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH12 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_6 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : ((Znth done vs 0) = (-1))) (PreH2 : (done < lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_7 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth = 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_8 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth = 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_9 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((depth - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth - 1 )) ”
.

Definition judge_complexity_safety_wit_10 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_11 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH2 : (0 <= retval)) (PreH3 : (retval <= 1)) (PreH4 : ((Znth done vs 0) <> (-1))) (PreH5 : (done < lines)) (PreH6 : (p3952_input lines claimed vs ls hs )) (PreH7 : (1 <= lines)) (PreH8 : (lines <= 100)) (PreH9 : (0 <= done)) (PreH10 : (done <= lines)) (PreH11 : (0 <= depth)) (PreH12 : (depth <= done)) (PreH13 : (0 <= maximum)) (PreH14 : (maximum <= done)) (PreH15 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH16 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_12 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_13 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_14 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  ((( &( "rank" ) )) # Int  |->_)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_15 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval <> 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_16 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth > 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((depth - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth - 1 )) ”
.

Definition judge_complexity_safety_wit_17 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth > 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_18 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth > 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_19 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth <= 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_20 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH2 : (depth > 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_21 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH2 : (depth > 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_22 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_23 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_24 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_25 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_26 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition judge_complexity_safety_wit_27 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition judge_complexity_safety_wit_28 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) < 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition judge_complexity_safety_wit_29 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) < 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (100 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 100) ”
.

Definition judge_complexity_safety_wit_30 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (((Znth (depth - 1 ) sr 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (depth - 1 ) sr 0) + 1 )) ”
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (((Znth (depth - 1 ) sr 0) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((Znth (depth - 1 ) sr 0) + 1 )) ”
).

Definition judge_complexity_safety_wit_30_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (((Znth (depth - 1 ) sr 0) + 1 ) <= INT_MAX) ”
.

Definition judge_complexity_safety_wit_30_split_goal_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((INT_MIN) <= ((Znth (depth - 1 ) sr 0) + 1 )) ”
.

Definition judge_complexity_safety_wit_31 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  (IntArray.full stack_ranks lines sr )
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_32 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((0 + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (0 + 1 )) ”
.

Definition judge_complexity_safety_wit_33 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  (IntArray.full stack_vars lines sv )
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_34 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH2 : (depth > 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_35 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH2 : (depth > 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_36 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_37 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_38 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_39 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_40 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> ((Znth (depth - 1 ) sr 0) + 1 ))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_41 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> ((Znth (depth - 1 ) sr 0) + 1 ))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_42 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_43 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (0 + 1 ))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_44 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_45 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_46 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_47 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_48 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_49 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_50 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition judge_complexity_safety_wit_51 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_52 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) > maximum)) (PreH2 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ False ”
.

Definition judge_complexity_safety_wit_53 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) > maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ False ”
.

Definition judge_complexity_safety_wit_54 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) > maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> (-1))
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ False ”
.

Definition judge_complexity_safety_wit_55 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ False ”
.

Definition judge_complexity_safety_wit_56 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  ((( &( "high" ) )) # Int  |-> (Znth done hs 0))
  **  (IntArray.full lower lines ls )
  **  ((( &( "low" ) )) # Int  |-> (Znth done ls 0))
  **  ((( &( "rank" ) )) # Int  |-> 0)
  **  ((( &( "duplicate" ) )) # Int  |-> retval)
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ False ”
.

Definition judge_complexity_safety_wit_57 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth - 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_58 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth - 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_59 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> ((Znth (depth - 1 ) sr 0) + 1 ))
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_60 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> ((Znth (depth - 1 ) sr 0) + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_61 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> (0 + 1 ))
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_62 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> (0 + 1 ))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_63 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_64 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_65 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_66 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> (Znth (depth - 1 ) sr 0))
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_67 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_68 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_69 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_70 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_71 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_72 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_73 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_74 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_75 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_76 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_77 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_78 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_79 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_80 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_81 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_82 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_83 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ ((done + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (done + 1 )) ”
.

Definition judge_complexity_safety_wit_84 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  ((( &( "variable" ) )) # Int  |-> (Znth done vs 0))
  **  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_85 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (done >= lines)) (PreH2 : (p3952_input lines claimed vs ls hs )) (PreH3 : (1 <= lines)) (PreH4 : (lines <= 100)) (PreH5 : (0 <= done)) (PreH6 : (done <= lines)) (PreH7 : (0 <= depth)) (PreH8 : (depth <= done)) (PreH9 : (0 <= maximum)) (PreH10 : (maximum <= done)) (PreH11 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH12 : (p3952_input lines claimed vs ls hs )),
  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_safety_wit_86 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : (done >= lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition judge_complexity_safety_wit_87 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : (done >= lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_88 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum = claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition judge_complexity_safety_wit_89 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum <> claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  ((( &( "lines" ) )) # Int  |-> lines)
  **  ((( &( "claimed" ) )) # Int  |-> claimed)
  **  ((( &( "variables" ) )) # Ptr  |-> variables)
  **  ((( &( "lower" ) )) # Ptr  |-> lower)
  **  ((( &( "upper" ) )) # Ptr  |-> upper)
  **  ((( &( "stack_vars" ) )) # Ptr  |-> stack_vars)
  **  ((( &( "stack_ranks" ) )) # Ptr  |-> stack_ranks)
  **  ((( &( "done" ) )) # Int  |-> done)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "maximum" ) )) # Int  |-> maximum)
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition judge_complexity_entail_wit_1 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (initial_vars: (@list Z)) (initial_ranks: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines initial_vars )
  **  (IntArray.full stack_ranks lines initial_ranks )
|--
  EX (sv: (@list Z))  (sr: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= lines) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (p3952_prefix vs ls hs sv sr 0 0 0 ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (initial_vars: (@list Z)) (initial_ranks: (@list Z)) (lines: Z) (claimed: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs initial_vars initial_ranks 0 0 0 ) ”
  &&  “ (0 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (1 <= lines) ”
  &&  emp
).

Definition judge_complexity_entail_wit_1_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (initial_vars: (@list Z)) (initial_ranks: (@list Z)) (lines: Z) (claimed: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs initial_vars initial_ranks 0 0 0 )
.

Definition judge_complexity_entail_wit_1_split_goal_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  (0 <= lines)
.

Definition judge_complexity_entail_wit_1_split_goal_3 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  (lines <= 100)
.

Definition judge_complexity_entail_wit_1_split_goal_4 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z)  (PreH1 : (p3952_input lines claimed vs ls hs )),
  (1 <= lines)
.

Definition judge_complexity_entail_wit_2_1 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth - 1 )) ”
  &&  “ ((depth - 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth - 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs sv sr (done + 1 ) (depth - 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_1_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs sv sr (done + 1 ) (depth - 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_2 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= ((Znth (depth - 1 ) sr 0) + 1 )) ”
  &&  “ (((Znth (depth - 1 ) sr 0) + 1 ) <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) ((Znth (depth - 1 ) sr 0) + 1 ) ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) (done + 1 ) (depth + 1 ) ((Znth (depth - 1 ) sr 0) + 1 ) ) ”
  &&  “ (((Znth (depth - 1 ) sr 0) + 1 ) <= (done + 1 )) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_2_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) (done + 1 ) (depth + 1 ) ((Znth (depth - 1 ) sr 0) + 1 ) )
.

Definition judge_complexity_entail_wit_2_2_split_goal_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (((Znth (depth - 1 ) sr 0) + 1 ) <= (done + 1 ))
.

Definition judge_complexity_entail_wit_2_3 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) (0 + 1 ) ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) (done + 1 ) (depth + 1 ) (0 + 1 ) ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_3_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) > maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) (done + 1 ) (depth + 1 ) (0 + 1 ) )
.

Definition judge_complexity_entail_wit_2_4 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= (Znth (depth - 1 ) sr 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) (Znth (depth - 1 ) sr 0) ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) (Znth (depth - 1 ) sr 0) ) ”
  &&  “ ((Znth (depth - 1 ) sr 0) <= (done + 1 )) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_4_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) (Znth (depth - 1 ) sr 0) )
.

Definition judge_complexity_entail_wit_2_4_split_goal_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  ((Znth (depth - 1 ) sr 0) <= (done + 1 ))
.

Definition judge_complexity_entail_wit_2_5 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= (Znth (depth - 1 ) sr 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) (Znth (depth - 1 ) sr 0) ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) (Znth (depth - 1 ) sr 0) ) ”
  &&  “ ((Znth (depth - 1 ) sr 0) <= (done + 1 )) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_5_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) (Znth (depth - 1 ) sr 0) )
.

Definition judge_complexity_entail_wit_2_5_split_goal_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) > maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  ((Znth (depth - 1 ) sr 0) <= (done + 1 ))
.

Definition judge_complexity_entail_wit_2_6 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((-1)) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_6_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((-1)) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_7 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((-1)) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_7_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((-1)) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_8 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((-1)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((-1)) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_8_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((-1) <= maximum)) (PreH2 : ((Znth done ls 0) > (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((-1)) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_9 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_9_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (((Znth (depth - 1 ) sr 0) + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (((Znth (depth - 1 ) sr 0) + 1 )) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_10 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_10_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((0 + 1 ) <= maximum)) (PreH2 : ((Znth done hs 0) = 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((0 + 1 )) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_11 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (0) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_11_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (0) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_12 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_12_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done ls 0) >= 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_13 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_13_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH6 : (depth > 0)) (PreH7 : (retval <> 1)) (PreH8 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH9 : (0 <= retval)) (PreH10 : (retval <= 1)) (PreH11 : ((Znth done vs 0) <> (-1))) (PreH12 : (done < lines)) (PreH13 : (p3952_input lines claimed vs ls hs )) (PreH14 : (1 <= lines)) (PreH15 : (lines <= 100)) (PreH16 : (0 <= done)) (PreH17 : (done <= lines)) (PreH18 : (0 <= depth)) (PreH19 : (depth <= done)) (PreH20 : (0 <= maximum)) (PreH21 : (maximum <= done)) (PreH22 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH23 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) ((Znth (depth - 1 ) sr 0)) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_entail_wit_2_14 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines ((@replace_Znth Z) (depth) (0) (sr)) )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
|--
  EX (sv_2: (@list Z))  (sr_2: (@list Z)) ,
  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= (done + 1 )) ”
  &&  “ ((done + 1 ) <= lines) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= (done + 1 )) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= (done + 1 )) ”
  &&  “ (p3952_prefix vs ls hs sv_2 sr_2 (done + 1 ) (depth + 1 ) maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv_2 )
  **  (IntArray.full stack_ranks lines sr_2 )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (0) (sr)) (done + 1 ) (depth + 1 ) maximum ) ”
  &&  emp
).

Definition judge_complexity_entail_wit_2_14_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (0 <= maximum)) (PreH2 : ((Znth done hs 0) <> 100)) (PreH3 : ((Znth done ls 0) < 100)) (PreH4 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH5 : (depth <= 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (p3952_prefix vs ls hs ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) ((@replace_Znth Z) (depth) (0) (sr)) (done + 1 ) (depth + 1 ) maximum )
.

Definition judge_complexity_return_wit_1 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum <> claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  EX (out_vars: (@list Z))  (out_ranks: (@list Z)) ,
  “ (0 = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines out_vars )
  **  (IntArray.full stack_ranks lines out_ranks )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum <> claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (0 = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  emp
).

Definition judge_complexity_return_wit_1_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum <> claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (0 = (p3952_result (vs) (ls) (hs) (claimed)))
.

Definition judge_complexity_return_wit_2 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum = claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  EX (out_vars: (@list Z))  (out_ranks: (@list Z)) ,
  “ (1 = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines out_vars )
  **  (IntArray.full stack_ranks lines out_ranks )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum = claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ (1 = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  emp
).

Definition judge_complexity_return_wit_2_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (maximum = claimed)) (PreH2 : (depth = 0)) (PreH3 : (done >= lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (1 = (p3952_result (vs) (ls) (hs) (claimed)))
.

Definition judge_complexity_return_wit_3 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : (done >= lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  EX (out_vars: (@list Z))  (out_ranks: (@list Z)) ,
  “ ((-1) = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines out_vars )
  **  (IntArray.full stack_ranks lines out_ranks )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : (done >= lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ ((-1) = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  emp
).

Definition judge_complexity_return_wit_3_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth <> 0)) (PreH2 : (done >= lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  ((-1) = (p3952_result (vs) (ls) (hs) (claimed)))
.

Definition judge_complexity_return_wit_4 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  EX (out_vars: (@list Z))  (out_ranks: (@list Z)) ,
  “ ((-1) = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines out_vars )
  **  (IntArray.full stack_ranks lines out_ranks )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ ((-1) = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  emp
).

Definition judge_complexity_return_wit_4_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (retval = 1)) (PreH2 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH3 : (0 <= retval)) (PreH4 : (retval <= 1)) (PreH5 : ((Znth done vs 0) <> (-1))) (PreH6 : (done < lines)) (PreH7 : (p3952_input lines claimed vs ls hs )) (PreH8 : (1 <= lines)) (PreH9 : (lines <= 100)) (PreH10 : (0 <= done)) (PreH11 : (done <= lines)) (PreH12 : (0 <= depth)) (PreH13 : (depth <= done)) (PreH14 : (0 <= maximum)) (PreH15 : (maximum <= done)) (PreH16 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH17 : (p3952_input lines claimed vs ls hs )),
  ((-1) = (p3952_result (vs) (ls) (hs) (claimed)))
.

Definition judge_complexity_return_wit_5 :=
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth = 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  EX (out_vars: (@list Z))  (out_ranks: (@list Z)) ,
  “ ((-1) = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines out_vars )
  **  (IntArray.full stack_ranks lines out_ranks )
) \/
(
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth = 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  TT && emp 
|--
  “ ((-1) = (p3952_result (vs) (ls) (hs) (claimed))) ”
  &&  emp
).

Definition judge_complexity_return_wit_5_split_goal_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (depth = 0)) (PreH2 : ((Znth done vs 0) = (-1))) (PreH3 : (done < lines)) (PreH4 : (p3952_input lines claimed vs ls hs )) (PreH5 : (1 <= lines)) (PreH6 : (lines <= 100)) (PreH7 : (0 <= done)) (PreH8 : (done <= lines)) (PreH9 : (0 <= depth)) (PreH10 : (depth <= done)) (PreH11 : (0 <= maximum)) (PreH12 : (maximum <= done)) (PreH13 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH14 : (p3952_input lines claimed vs ls hs )),
  ((-1) = (p3952_result (vs) (ls) (hs) (claimed)))
.

Definition judge_complexity_partial_solve_wit_1 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : (done < lines)) (PreH2 : (p3952_input lines claimed vs ls hs )) (PreH3 : (1 <= lines)) (PreH4 : (lines <= 100)) (PreH5 : (0 <= done)) (PreH6 : (done <= lines)) (PreH7 : (0 <= depth)) (PreH8 : (depth <= done)) (PreH9 : (0 <= maximum)) (PreH10 : (maximum <= done)) (PreH11 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH12 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((variables + (done * sizeof(INT)))) # Int  |-> (Znth done vs 0))
  **  (IntArray.missing_i variables done 0 lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_2 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z)  (PreH1 : ((Znth done vs 0) <> (-1))) (PreH2 : (done < lines)) (PreH3 : (p3952_input lines claimed vs ls hs )) (PreH4 : (1 <= lines)) (PreH5 : (lines <= 100)) (PreH6 : (0 <= done)) (PreH7 : (done <= lines)) (PreH8 : (0 <= depth)) (PreH9 : (depth <= done)) (PreH10 : (0 <= maximum)) (PreH11 : (maximum <= done)) (PreH12 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH13 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= lines) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_3 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth > 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) sr 0))
  **  (IntArray.missing_i stack_ranks (depth - 1 ) 0 lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
.

Definition judge_complexity_partial_solve_wit_4 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth > 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
|--
  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((lower + (done * sizeof(INT)))) # Int  |-> (Znth done ls 0))
  **  (IntArray.missing_i lower done 0 lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full upper lines hs )
.

Definition judge_complexity_partial_solve_wit_5 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth <= 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((lower + (done * sizeof(INT)))) # Int  |-> (Znth done ls 0))
  **  (IntArray.missing_i lower done 0 lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_6 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth > 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full upper lines hs )
|--
  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((upper + (done * sizeof(INT)))) # Int  |-> (Znth done hs 0))
  **  (IntArray.missing_i upper done 0 lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_7 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : (depth <= 0)) (PreH2 : (retval <> 1)) (PreH3 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH4 : (0 <= retval)) (PreH5 : (retval <= 1)) (PreH6 : ((Znth done vs 0) <> (-1))) (PreH7 : (done < lines)) (PreH8 : (p3952_input lines claimed vs ls hs )) (PreH9 : (1 <= lines)) (PreH10 : (lines <= 100)) (PreH11 : (0 <= done)) (PreH12 : (done <= lines)) (PreH13 : (0 <= depth)) (PreH14 : (depth <= done)) (PreH15 : (0 <= maximum)) (PreH16 : (maximum <= done)) (PreH17 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH18 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full lower lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((upper + (done * sizeof(INT)))) # Int  |-> (Znth done hs 0))
  **  (IntArray.missing_i upper done 0 lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_8 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH2 : (depth > 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth (depth - 1 ) sr 0) < 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_9 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done ls 0) > (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_10 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done ls 0) > (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_11 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done hs 0) = 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_12 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done hs 0) = 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_13 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done ls 0) >= 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_14 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done ls 0) >= 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_15 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done hs 0) <> 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_16 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_vars lines sv )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done hs 0) <> 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_vars + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_vars depth 0 lines sv )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
.

Definition judge_complexity_partial_solve_wit_17 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth (depth - 1 ) sr 0) < 0)) (PreH2 : (depth > 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth (depth - 1 ) sr 0) < 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_18 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH3 : (depth > 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done ls 0) > (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_19 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) > (Znth done hs 0))) (PreH2 : (depth <= 0)) (PreH3 : (retval <> 1)) (PreH4 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH5 : (0 <= retval)) (PreH6 : (retval <= 1)) (PreH7 : ((Znth done vs 0) <> (-1))) (PreH8 : (done < lines)) (PreH9 : (p3952_input lines claimed vs ls hs )) (PreH10 : (1 <= lines)) (PreH11 : (lines <= 100)) (PreH12 : (0 <= done)) (PreH13 : (done <= lines)) (PreH14 : (0 <= depth)) (PreH15 : (depth <= done)) (PreH16 : (0 <= maximum)) (PreH17 : (maximum <= done)) (PreH18 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH19 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done ls 0) > (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_20 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done hs 0) = 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_21 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) = 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done hs 0) = 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_22 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : (depth <= 0)) (PreH4 : (retval <> 1)) (PreH5 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH6 : (0 <= retval)) (PreH7 : (retval <= 1)) (PreH8 : ((Znth done vs 0) <> (-1))) (PreH9 : (done < lines)) (PreH10 : (p3952_input lines claimed vs ls hs )) (PreH11 : (1 <= lines)) (PreH12 : (lines <= 100)) (PreH13 : (0 <= done)) (PreH14 : (done <= lines)) (PreH15 : (0 <= depth)) (PreH16 : (depth <= done)) (PreH17 : (0 <= maximum)) (PreH18 : (maximum <= done)) (PreH19 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH20 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done ls 0) >= 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_23 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done ls 0) >= 100)) (PreH2 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH3 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH4 : (depth > 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done ls 0) >= 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_24 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : ((Znth (depth - 1 ) sr 0) >= 0)) (PreH5 : (depth > 0)) (PreH6 : (retval <> 1)) (PreH7 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH8 : (0 <= retval)) (PreH9 : (retval <= 1)) (PreH10 : ((Znth done vs 0) <> (-1))) (PreH11 : (done < lines)) (PreH12 : (p3952_input lines claimed vs ls hs )) (PreH13 : (1 <= lines)) (PreH14 : (lines <= 100)) (PreH15 : (0 <= done)) (PreH16 : (done <= lines)) (PreH17 : (0 <= depth)) (PreH18 : (depth <= done)) (PreH19 : (0 <= maximum)) (PreH20 : (maximum <= done)) (PreH21 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH22 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full stack_ranks lines sr )
  **  (IntArray.full variables lines vs )
|--
  “ ((Znth done hs 0) <> 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ ((Znth (depth - 1 ) sr 0) >= 0) ”
  &&  “ (depth > 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Definition judge_complexity_partial_solve_wit_25 :=
forall (vs: (@list Z)) (ls: (@list Z)) (hs: (@list Z)) (lines: Z) (claimed: Z) (variables: Z) (lower: Z) (upper: Z) (stack_vars: Z) (stack_ranks: Z) (sv: (@list Z)) (sr: (@list Z)) (done: Z) (depth: Z) (maximum: Z) (retval: Z)  (PreH1 : ((Znth done hs 0) <> 100)) (PreH2 : ((Znth done ls 0) < 100)) (PreH3 : ((Znth done ls 0) <= (Znth done hs 0))) (PreH4 : (depth <= 0)) (PreH5 : (retval <> 1)) (PreH6 : (retval = (p3952_contains (sv) (depth) ((Znth done vs 0))))) (PreH7 : (0 <= retval)) (PreH8 : (retval <= 1)) (PreH9 : ((Znth done vs 0) <> (-1))) (PreH10 : (done < lines)) (PreH11 : (p3952_input lines claimed vs ls hs )) (PreH12 : (1 <= lines)) (PreH13 : (lines <= 100)) (PreH14 : (0 <= done)) (PreH15 : (done <= lines)) (PreH16 : (0 <= depth)) (PreH17 : (depth <= done)) (PreH18 : (0 <= maximum)) (PreH19 : (maximum <= done)) (PreH20 : (p3952_prefix vs ls hs sv sr done depth maximum )) (PreH21 : (p3952_input lines claimed vs ls hs )),
  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
  **  (IntArray.full stack_ranks lines sr )
|--
  “ ((Znth done hs 0) <> 100) ”
  &&  “ ((Znth done ls 0) < 100) ”
  &&  “ ((Znth done ls 0) <= (Znth done hs 0)) ”
  &&  “ (depth <= 0) ”
  &&  “ (retval <> 1) ”
  &&  “ (retval = (p3952_contains (sv) (depth) ((Znth done vs 0)))) ”
  &&  “ (0 <= retval) ”
  &&  “ (retval <= 1) ”
  &&  “ ((Znth done vs 0) <> (-1)) ”
  &&  “ (done < lines) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  “ (1 <= lines) ”
  &&  “ (lines <= 100) ”
  &&  “ (0 <= done) ”
  &&  “ (done <= lines) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= done) ”
  &&  “ (0 <= maximum) ”
  &&  “ (maximum <= done) ”
  &&  “ (p3952_prefix vs ls hs sv sr done depth maximum ) ”
  &&  “ (p3952_input lines claimed vs ls hs ) ”
  &&  (((stack_ranks + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i stack_ranks depth 0 lines sr )
  **  (IntArray.full stack_vars lines ((@replace_Znth Z) (depth) ((Znth done vs 0)) (sv)) )
  **  (IntArray.full upper lines hs )
  **  (IntArray.full lower lines ls )
  **  (IntArray.full variables lines vs )
.

Module Type VC_Correct.

Include int_array_Strategy_Correct.
Include uint_array_Strategy_Correct.
Include undef_uint_array_Strategy_Correct.
Include array_shape_Strategy_Correct.

Axiom proof_of_active_variable_safety_wit_1 : active_variable_safety_wit_1.
Axiom proof_of_active_variable_safety_wit_2 : active_variable_safety_wit_2.
Axiom proof_of_active_variable_safety_wit_3 : active_variable_safety_wit_3.
Axiom proof_of_active_variable_safety_wit_4 : active_variable_safety_wit_4.
Axiom proof_of_active_variable_safety_wit_5 : active_variable_safety_wit_5.
Axiom proof_of_active_variable_entail_wit_1 : active_variable_entail_wit_1.
Axiom proof_of_active_variable_entail_wit_2 : active_variable_entail_wit_2.
Axiom proof_of_active_variable_return_wit_1 : active_variable_return_wit_1.
Axiom proof_of_active_variable_return_wit_2 : active_variable_return_wit_2.
Axiom proof_of_active_variable_partial_solve_wit_1 : active_variable_partial_solve_wit_1.
Axiom proof_of_judge_complexity_safety_wit_1 : judge_complexity_safety_wit_1.
Axiom proof_of_judge_complexity_safety_wit_2 : judge_complexity_safety_wit_2.
Axiom proof_of_judge_complexity_safety_wit_3 : judge_complexity_safety_wit_3.
Axiom proof_of_judge_complexity_safety_wit_4 : judge_complexity_safety_wit_4.
Axiom proof_of_judge_complexity_safety_wit_5 : judge_complexity_safety_wit_5.
Axiom proof_of_judge_complexity_safety_wit_6 : judge_complexity_safety_wit_6.
Axiom proof_of_judge_complexity_safety_wit_7 : judge_complexity_safety_wit_7.
Axiom proof_of_judge_complexity_safety_wit_8 : judge_complexity_safety_wit_8.
Axiom proof_of_judge_complexity_safety_wit_9 : judge_complexity_safety_wit_9.
Axiom proof_of_judge_complexity_safety_wit_10 : judge_complexity_safety_wit_10.
Axiom proof_of_judge_complexity_safety_wit_11 : judge_complexity_safety_wit_11.
Axiom proof_of_judge_complexity_safety_wit_12 : judge_complexity_safety_wit_12.
Axiom proof_of_judge_complexity_safety_wit_13 : judge_complexity_safety_wit_13.
Axiom proof_of_judge_complexity_safety_wit_14 : judge_complexity_safety_wit_14.
Axiom proof_of_judge_complexity_safety_wit_15 : judge_complexity_safety_wit_15.
Axiom proof_of_judge_complexity_safety_wit_16 : judge_complexity_safety_wit_16.
Axiom proof_of_judge_complexity_safety_wit_17 : judge_complexity_safety_wit_17.
Axiom proof_of_judge_complexity_safety_wit_18 : judge_complexity_safety_wit_18.
Axiom proof_of_judge_complexity_safety_wit_19 : judge_complexity_safety_wit_19.
Axiom proof_of_judge_complexity_safety_wit_20 : judge_complexity_safety_wit_20.
Axiom proof_of_judge_complexity_safety_wit_21 : judge_complexity_safety_wit_21.
Axiom proof_of_judge_complexity_safety_wit_22 : judge_complexity_safety_wit_22.
Axiom proof_of_judge_complexity_safety_wit_23 : judge_complexity_safety_wit_23.
Axiom proof_of_judge_complexity_safety_wit_24 : judge_complexity_safety_wit_24.
Axiom proof_of_judge_complexity_safety_wit_25 : judge_complexity_safety_wit_25.
Axiom proof_of_judge_complexity_safety_wit_26 : judge_complexity_safety_wit_26.
Axiom proof_of_judge_complexity_safety_wit_27 : judge_complexity_safety_wit_27.
Axiom proof_of_judge_complexity_safety_wit_28 : judge_complexity_safety_wit_28.
Axiom proof_of_judge_complexity_safety_wit_29 : judge_complexity_safety_wit_29.
Axiom proof_of_judge_complexity_safety_wit_30 : judge_complexity_safety_wit_30.
Axiom proof_of_judge_complexity_safety_wit_31 : judge_complexity_safety_wit_31.
Axiom proof_of_judge_complexity_safety_wit_32 : judge_complexity_safety_wit_32.
Axiom proof_of_judge_complexity_safety_wit_33 : judge_complexity_safety_wit_33.
Axiom proof_of_judge_complexity_safety_wit_34 : judge_complexity_safety_wit_34.
Axiom proof_of_judge_complexity_safety_wit_35 : judge_complexity_safety_wit_35.
Axiom proof_of_judge_complexity_safety_wit_36 : judge_complexity_safety_wit_36.
Axiom proof_of_judge_complexity_safety_wit_37 : judge_complexity_safety_wit_37.
Axiom proof_of_judge_complexity_safety_wit_38 : judge_complexity_safety_wit_38.
Axiom proof_of_judge_complexity_safety_wit_39 : judge_complexity_safety_wit_39.
Axiom proof_of_judge_complexity_safety_wit_40 : judge_complexity_safety_wit_40.
Axiom proof_of_judge_complexity_safety_wit_41 : judge_complexity_safety_wit_41.
Axiom proof_of_judge_complexity_safety_wit_42 : judge_complexity_safety_wit_42.
Axiom proof_of_judge_complexity_safety_wit_43 : judge_complexity_safety_wit_43.
Axiom proof_of_judge_complexity_safety_wit_44 : judge_complexity_safety_wit_44.
Axiom proof_of_judge_complexity_safety_wit_45 : judge_complexity_safety_wit_45.
Axiom proof_of_judge_complexity_safety_wit_46 : judge_complexity_safety_wit_46.
Axiom proof_of_judge_complexity_safety_wit_47 : judge_complexity_safety_wit_47.
Axiom proof_of_judge_complexity_safety_wit_48 : judge_complexity_safety_wit_48.
Axiom proof_of_judge_complexity_safety_wit_49 : judge_complexity_safety_wit_49.
Axiom proof_of_judge_complexity_safety_wit_50 : judge_complexity_safety_wit_50.
Axiom proof_of_judge_complexity_safety_wit_51 : judge_complexity_safety_wit_51.
Axiom proof_of_judge_complexity_safety_wit_52 : judge_complexity_safety_wit_52.
Axiom proof_of_judge_complexity_safety_wit_53 : judge_complexity_safety_wit_53.
Axiom proof_of_judge_complexity_safety_wit_54 : judge_complexity_safety_wit_54.
Axiom proof_of_judge_complexity_safety_wit_55 : judge_complexity_safety_wit_55.
Axiom proof_of_judge_complexity_safety_wit_56 : judge_complexity_safety_wit_56.
Axiom proof_of_judge_complexity_safety_wit_57 : judge_complexity_safety_wit_57.
Axiom proof_of_judge_complexity_safety_wit_58 : judge_complexity_safety_wit_58.
Axiom proof_of_judge_complexity_safety_wit_59 : judge_complexity_safety_wit_59.
Axiom proof_of_judge_complexity_safety_wit_60 : judge_complexity_safety_wit_60.
Axiom proof_of_judge_complexity_safety_wit_61 : judge_complexity_safety_wit_61.
Axiom proof_of_judge_complexity_safety_wit_62 : judge_complexity_safety_wit_62.
Axiom proof_of_judge_complexity_safety_wit_63 : judge_complexity_safety_wit_63.
Axiom proof_of_judge_complexity_safety_wit_64 : judge_complexity_safety_wit_64.
Axiom proof_of_judge_complexity_safety_wit_65 : judge_complexity_safety_wit_65.
Axiom proof_of_judge_complexity_safety_wit_66 : judge_complexity_safety_wit_66.
Axiom proof_of_judge_complexity_safety_wit_67 : judge_complexity_safety_wit_67.
Axiom proof_of_judge_complexity_safety_wit_68 : judge_complexity_safety_wit_68.
Axiom proof_of_judge_complexity_safety_wit_69 : judge_complexity_safety_wit_69.
Axiom proof_of_judge_complexity_safety_wit_70 : judge_complexity_safety_wit_70.
Axiom proof_of_judge_complexity_safety_wit_71 : judge_complexity_safety_wit_71.
Axiom proof_of_judge_complexity_safety_wit_72 : judge_complexity_safety_wit_72.
Axiom proof_of_judge_complexity_safety_wit_73 : judge_complexity_safety_wit_73.
Axiom proof_of_judge_complexity_safety_wit_74 : judge_complexity_safety_wit_74.
Axiom proof_of_judge_complexity_safety_wit_75 : judge_complexity_safety_wit_75.
Axiom proof_of_judge_complexity_safety_wit_76 : judge_complexity_safety_wit_76.
Axiom proof_of_judge_complexity_safety_wit_77 : judge_complexity_safety_wit_77.
Axiom proof_of_judge_complexity_safety_wit_78 : judge_complexity_safety_wit_78.
Axiom proof_of_judge_complexity_safety_wit_79 : judge_complexity_safety_wit_79.
Axiom proof_of_judge_complexity_safety_wit_80 : judge_complexity_safety_wit_80.
Axiom proof_of_judge_complexity_safety_wit_81 : judge_complexity_safety_wit_81.
Axiom proof_of_judge_complexity_safety_wit_82 : judge_complexity_safety_wit_82.
Axiom proof_of_judge_complexity_safety_wit_83 : judge_complexity_safety_wit_83.
Axiom proof_of_judge_complexity_safety_wit_84 : judge_complexity_safety_wit_84.
Axiom proof_of_judge_complexity_safety_wit_85 : judge_complexity_safety_wit_85.
Axiom proof_of_judge_complexity_safety_wit_86 : judge_complexity_safety_wit_86.
Axiom proof_of_judge_complexity_safety_wit_87 : judge_complexity_safety_wit_87.
Axiom proof_of_judge_complexity_safety_wit_88 : judge_complexity_safety_wit_88.
Axiom proof_of_judge_complexity_safety_wit_89 : judge_complexity_safety_wit_89.
Axiom proof_of_judge_complexity_entail_wit_1 : judge_complexity_entail_wit_1.
Axiom proof_of_judge_complexity_entail_wit_2_1 : judge_complexity_entail_wit_2_1.
Axiom proof_of_judge_complexity_entail_wit_2_2 : judge_complexity_entail_wit_2_2.
Axiom proof_of_judge_complexity_entail_wit_2_3 : judge_complexity_entail_wit_2_3.
Axiom proof_of_judge_complexity_entail_wit_2_4 : judge_complexity_entail_wit_2_4.
Axiom proof_of_judge_complexity_entail_wit_2_5 : judge_complexity_entail_wit_2_5.
Axiom proof_of_judge_complexity_entail_wit_2_6 : judge_complexity_entail_wit_2_6.
Axiom proof_of_judge_complexity_entail_wit_2_7 : judge_complexity_entail_wit_2_7.
Axiom proof_of_judge_complexity_entail_wit_2_8 : judge_complexity_entail_wit_2_8.
Axiom proof_of_judge_complexity_entail_wit_2_9 : judge_complexity_entail_wit_2_9.
Axiom proof_of_judge_complexity_entail_wit_2_10 : judge_complexity_entail_wit_2_10.
Axiom proof_of_judge_complexity_entail_wit_2_11 : judge_complexity_entail_wit_2_11.
Axiom proof_of_judge_complexity_entail_wit_2_12 : judge_complexity_entail_wit_2_12.
Axiom proof_of_judge_complexity_entail_wit_2_13 : judge_complexity_entail_wit_2_13.
Axiom proof_of_judge_complexity_entail_wit_2_14 : judge_complexity_entail_wit_2_14.
Axiom proof_of_judge_complexity_return_wit_1 : judge_complexity_return_wit_1.
Axiom proof_of_judge_complexity_return_wit_2 : judge_complexity_return_wit_2.
Axiom proof_of_judge_complexity_return_wit_3 : judge_complexity_return_wit_3.
Axiom proof_of_judge_complexity_return_wit_4 : judge_complexity_return_wit_4.
Axiom proof_of_judge_complexity_return_wit_5 : judge_complexity_return_wit_5.
Axiom proof_of_judge_complexity_partial_solve_wit_1 : judge_complexity_partial_solve_wit_1.
Axiom proof_of_judge_complexity_partial_solve_wit_2 : judge_complexity_partial_solve_wit_2.
Axiom proof_of_judge_complexity_partial_solve_wit_3 : judge_complexity_partial_solve_wit_3.
Axiom proof_of_judge_complexity_partial_solve_wit_4 : judge_complexity_partial_solve_wit_4.
Axiom proof_of_judge_complexity_partial_solve_wit_5 : judge_complexity_partial_solve_wit_5.
Axiom proof_of_judge_complexity_partial_solve_wit_6 : judge_complexity_partial_solve_wit_6.
Axiom proof_of_judge_complexity_partial_solve_wit_7 : judge_complexity_partial_solve_wit_7.
Axiom proof_of_judge_complexity_partial_solve_wit_8 : judge_complexity_partial_solve_wit_8.
Axiom proof_of_judge_complexity_partial_solve_wit_9 : judge_complexity_partial_solve_wit_9.
Axiom proof_of_judge_complexity_partial_solve_wit_10 : judge_complexity_partial_solve_wit_10.
Axiom proof_of_judge_complexity_partial_solve_wit_11 : judge_complexity_partial_solve_wit_11.
Axiom proof_of_judge_complexity_partial_solve_wit_12 : judge_complexity_partial_solve_wit_12.
Axiom proof_of_judge_complexity_partial_solve_wit_13 : judge_complexity_partial_solve_wit_13.
Axiom proof_of_judge_complexity_partial_solve_wit_14 : judge_complexity_partial_solve_wit_14.
Axiom proof_of_judge_complexity_partial_solve_wit_15 : judge_complexity_partial_solve_wit_15.
Axiom proof_of_judge_complexity_partial_solve_wit_16 : judge_complexity_partial_solve_wit_16.
Axiom proof_of_judge_complexity_partial_solve_wit_17 : judge_complexity_partial_solve_wit_17.
Axiom proof_of_judge_complexity_partial_solve_wit_18 : judge_complexity_partial_solve_wit_18.
Axiom proof_of_judge_complexity_partial_solve_wit_19 : judge_complexity_partial_solve_wit_19.
Axiom proof_of_judge_complexity_partial_solve_wit_20 : judge_complexity_partial_solve_wit_20.
Axiom proof_of_judge_complexity_partial_solve_wit_21 : judge_complexity_partial_solve_wit_21.
Axiom proof_of_judge_complexity_partial_solve_wit_22 : judge_complexity_partial_solve_wit_22.
Axiom proof_of_judge_complexity_partial_solve_wit_23 : judge_complexity_partial_solve_wit_23.
Axiom proof_of_judge_complexity_partial_solve_wit_24 : judge_complexity_partial_solve_wit_24.
Axiom proof_of_judge_complexity_partial_solve_wit_25 : judge_complexity_partial_solve_wit_25.

End VC_Correct.
