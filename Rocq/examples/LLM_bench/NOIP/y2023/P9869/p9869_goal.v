From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9869 Require Import p9869_c_program.
From SimpleC.EE.LLM_bench.NOIP.y2023.P9869 Require Import p9869_c_program_spec.
Import p9869_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Require Import SimpleC.EE.LLM_bench.NOIP.y2023.P9869.p9869_lib.
Local Open Scope sac_scope.

(*----- Function minimum_unknown_count -----*)

Definition minimum_unknown_count_safety_wit_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (initial_expressions: (@list Z)) (initial_states: (@list Z)) (initial_path: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z)  (PreH1 : (1 <= variable_count)) (PreH2 : (variable_count <= 100000)) (PreH3 : (1 <= instruction_count)) (PreH4 : (instruction_count <= 100000)) (PreH5 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))),
  ((( &( "known_constant" ) )) # Int  |->_)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) initial_expressions )
  **  (IntArray.full states (variable_count + 1 ) initial_states )
  **  (IntArray.full path variable_count initial_path )
|--
  “ ((variable_count + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (variable_count + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (initial_expressions: (@list Z)) (initial_states: (@list Z)) (initial_path: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z)  (PreH1 : (1 <= variable_count)) (PreH2 : (variable_count <= 100000)) (PreH3 : (1 <= instruction_count)) (PreH4 : (instruction_count <= 100000)) (PreH5 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))),
  ((( &( "known_constant" ) )) # Int  |->_)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) initial_expressions )
  **  (IntArray.full states (variable_count + 1 ) initial_states )
  **  (IntArray.full path variable_count initial_path )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (initial_expressions: (@list Z)) (initial_states: (@list Z)) (initial_path: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z)  (PreH1 : (1 <= variable_count)) (PreH2 : (variable_count <= 100000)) (PreH3 : (1 <= instruction_count)) (PreH4 : (instruction_count <= 100000)) (PreH5 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))),
  ((( &( "index" ) )) # Int  |->_)
  **  ((( &( "known_constant" ) )) # Int  |-> (variable_count + 1 ))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) initial_expressions )
  **  (IntArray.full states (variable_count + 1 ) initial_states )
  **  (IntArray.full path variable_count initial_path )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_4 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_5 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_6 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (index) ((-1)) (state_values)) )
  **  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((index + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (index + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_7 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (index) ((-1)) (state_values)) )
  **  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "index" ) )) # Int  |-> index)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_8 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  ((( &( "step" ) )) # Int  |->_)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_9 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step < instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_10 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) > variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (variable_count <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_11 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (0 >= (Znth step encoded 0))) (PreH2 : (step < instruction_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (0 <= step)) (PreH10 : (step <= instruction_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH13 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (variable_count <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_12 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : ((Znth step encoded 0) > variable_count)) (PreH3 : (0 < (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_13 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) <= (Znth step encoded 0))) (PreH2 : ((Znth step encoded 0) > variable_count)) (PreH3 : (0 < (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_14 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) <= (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_15 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_16 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth (-(Znth step encoded 0)) expr_values 0) <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_17 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  ((( &( "operand" ) )) # Int  |-> (Znth step encoded 0))
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "destination" ) )) # Int  |-> (Znth step targets 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_18 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_19 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_20 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_21 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_22 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_23 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_24 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_25 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_26 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((step + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (step + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_27 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "step" ) )) # Int  |-> step)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_28 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  ((( &( "answer" ) )) # Int  |->_)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_29 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  ((( &( "start" ) )) # Int  |->_)
  **  ((( &( "answer" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_30 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : (start <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_31 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : (start <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_32 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) = (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  ((( &( "depth" ) )) # Int  |->_)
  **  ((( &( "vertex" ) )) # Int  |-> start)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_33 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) = (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  ((( &( "parity" ) )) # Int  |->_)
  **  ((( &( "depth" ) )) # Int  |-> 0)
  **  ((( &( "vertex" ) )) # Int  |-> start)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_34 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_35 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <= variable_count)) (PreH2 : (0 < vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_36 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <= variable_count)) (PreH2 : (0 < vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_37 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (((-2) - parity ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((-2) - parity )) ”
.

Definition minimum_unknown_count_safety_wit_38 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (2 <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_39 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minimum_unknown_count_safety_wit_40 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
|--
  “ ((depth + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_41 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_42 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  ((( &( "expression" ) )) # Int  |-> (Znth vertex expr_values 0))
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_43 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  ((( &( "expression" ) )) # Int  |-> (Znth vertex expr_values 0))
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
|--
  “ ((1 - parity ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1 - parity )) ”
.

Definition minimum_unknown_count_safety_wit_44 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  ((( &( "expression" ) )) # Int  |-> (Znth vertex expr_values 0))
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_45 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  ((( &( "expression" ) )) # Int  |-> (Znth vertex expr_values 0))
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> (depth + 1 ))
  **  ((( &( "parity" ) )) # Int  |-> (1 - parity ))
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
|--
  “ ((Znth vertex expr_values 0) <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_46 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex > variable_count)) (PreH2 : (0 < vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |->_)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_47 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (0 >= vertex)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |->_)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_48 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) <> (-1))) (PreH2 : (vertex <= variable_count)) (PreH3 : (0 < vertex)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (1 <= start)) (PreH11 : (start <= variable_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH15 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH16 : (ClassifiedVariables variable_count expr_values state_values )) (PreH17 : (0 <= answer)) (PreH18 : (answer <= variable_count)) (PreH19 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH20 : (0 <= vertex)) (PreH21 : (vertex <= known_constant)) (PreH22 : (0 <= depth)) (PreH23 : (depth <= variable_count)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |->_)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_49 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex > variable_count)) (PreH2 : (0 < vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_50 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (0 >= vertex)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_51 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) <> (-1))) (PreH2 : (vertex <= variable_count)) (PreH3 : (0 < vertex)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (1 <= start)) (PreH11 : (start <= variable_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH15 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH16 : (ClassifiedVariables variable_count expr_values state_values )) (PreH17 : (0 <= answer)) (PreH18 : (answer <= variable_count)) (PreH19 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH20 : (0 <= vertex)) (PreH21 : (vertex <= known_constant)) (PreH22 : (0 <= depth)) (PreH23 : (depth <= variable_count)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_52 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex = 0)) (PreH2 : (vertex > variable_count)) (PreH3 : (0 < vertex)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (1 <= start)) (PreH11 : (start <= variable_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH15 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH16 : (ClassifiedVariables variable_count expr_values state_values )) (PreH17 : (0 <= answer)) (PreH18 : (answer <= variable_count)) (PreH19 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH20 : (0 <= vertex)) (PreH21 : (vertex <= known_constant)) (PreH22 : (0 <= depth)) (PreH23 : (depth <= variable_count)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_53 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <> 0)) (PreH2 : (0 >= vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_54 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex = 0)) (PreH2 : ((Znth vertex state_values 0) <> (-1))) (PreH3 : (vertex <= variable_count)) (PreH4 : (0 < vertex)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (1 <= start)) (PreH12 : (start <= variable_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH16 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH17 : (ClassifiedVariables variable_count expr_values state_values )) (PreH18 : (0 <= answer)) (PreH19 : (answer <= variable_count)) (PreH20 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH21 : (0 <= vertex)) (PreH22 : (vertex <= known_constant)) (PreH23 : (0 <= depth)) (PreH24 : (depth <= variable_count)) (PreH25 : (0 <= parity)) (PreH26 : (parity <= 1)) (PreH27 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_55 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex = 0)) (PreH2 : (0 >= vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_56 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <> known_constant)) (PreH2 : (vertex <> 0)) (PreH3 : (vertex > variable_count)) (PreH4 : (0 < vertex)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (1 <= start)) (PreH12 : (start <= variable_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH16 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH17 : (ClassifiedVariables variable_count expr_values state_values )) (PreH18 : (0 <= answer)) (PreH19 : (answer <= variable_count)) (PreH20 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH21 : (0 <= vertex)) (PreH22 : (vertex <= known_constant)) (PreH23 : (0 <= depth)) (PreH24 : (depth <= variable_count)) (PreH25 : (0 <= parity)) (PreH26 : (parity <= 1)) (PreH27 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_57 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex = known_constant)) (PreH2 : (vertex <> 0)) (PreH3 : ((Znth vertex state_values 0) <> (-1))) (PreH4 : (vertex <= variable_count)) (PreH5 : (0 < vertex)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (1 <= start)) (PreH13 : (start <= variable_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH17 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH18 : (ClassifiedVariables variable_count expr_values state_values )) (PreH19 : (0 <= answer)) (PreH20 : (answer <= variable_count)) (PreH21 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= depth)) (PreH25 : (depth <= variable_count)) (PreH26 : (0 <= parity)) (PreH27 : (parity <= 1)) (PreH28 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_58 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <> known_constant)) (PreH2 : (vertex <> 0)) (PreH3 : ((Znth vertex state_values 0) <> (-1))) (PreH4 : (vertex <= variable_count)) (PreH5 : (0 < vertex)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (1 <= start)) (PreH13 : (start <= variable_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH17 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH18 : (ClassifiedVariables variable_count expr_values state_values )) (PreH19 : (0 <= answer)) (PreH20 : (answer <= variable_count)) (PreH21 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= depth)) (PreH25 : (depth <= variable_count)) (PreH26 : (0 <= parity)) (PreH27 : (parity <= 1)) (PreH28 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_59 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) = 1)) (PreH2 : (vertex <> known_constant)) (PreH3 : (vertex <> 0)) (PreH4 : ((Znth vertex state_values 0) <> (-1))) (PreH5 : (vertex <= variable_count)) (PreH6 : (0 < vertex)) (PreH7 : (known_constant = (variable_count + 1 ))) (PreH8 : (1 <= variable_count)) (PreH9 : (variable_count <= 100000)) (PreH10 : (1 <= instruction_count)) (PreH11 : (instruction_count <= 100000)) (PreH12 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH13 : (1 <= start)) (PreH14 : (start <= variable_count)) (PreH15 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH18 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH19 : (ClassifiedVariables variable_count expr_values state_values )) (PreH20 : (0 <= answer)) (PreH21 : (answer <= variable_count)) (PreH22 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH23 : (0 <= vertex)) (PreH24 : (vertex <= known_constant)) (PreH25 : (0 <= depth)) (PreH26 : (depth <= variable_count)) (PreH27 : (0 <= parity)) (PreH28 : (parity <= 1)) (PreH29 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_60 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) <> 1)) (PreH2 : (vertex <> known_constant)) (PreH3 : (vertex <> 0)) (PreH4 : ((Znth vertex state_values 0) <> (-1))) (PreH5 : (vertex <= variable_count)) (PreH6 : (0 < vertex)) (PreH7 : (known_constant = (variable_count + 1 ))) (PreH8 : (1 <= variable_count)) (PreH9 : (variable_count <= 100000)) (PreH10 : (1 <= instruction_count)) (PreH11 : (instruction_count <= 100000)) (PreH12 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH13 : (1 <= start)) (PreH14 : (start <= variable_count)) (PreH15 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH18 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH19 : (ClassifiedVariables variable_count expr_values state_values )) (PreH20 : (0 <= answer)) (PreH21 : (answer <= variable_count)) (PreH22 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH23 : (0 <= vertex)) (PreH24 : (vertex <= known_constant)) (PreH25 : (0 <= depth)) (PreH26 : (depth <= variable_count)) (PreH27 : (0 <= parity)) (PreH28 : (parity <= 1)) (PreH29 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_61 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) <> 1)) (PreH2 : (vertex <> known_constant)) (PreH3 : (vertex <> 0)) (PreH4 : ((Znth vertex state_values 0) <> (-1))) (PreH5 : (vertex <= variable_count)) (PreH6 : (0 < vertex)) (PreH7 : (known_constant = (variable_count + 1 ))) (PreH8 : (1 <= variable_count)) (PreH9 : (variable_count <= 100000)) (PreH10 : (1 <= instruction_count)) (PreH11 : (instruction_count <= 100000)) (PreH12 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH13 : (1 <= start)) (PreH14 : (start <= variable_count)) (PreH15 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH18 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH19 : (ClassifiedVariables variable_count expr_values state_values )) (PreH20 : (0 <= answer)) (PreH21 : (answer <= variable_count)) (PreH22 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH23 : (0 <= vertex)) (PreH24 : (vertex <= known_constant)) (PreH25 : (0 <= depth)) (PreH26 : (depth <= variable_count)) (PreH27 : (0 <= parity)) (PreH28 : (parity <= 1)) (PreH29 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_62 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) < (-1))) (PreH2 : ((Znth vertex state_values 0) <> 1)) (PreH3 : (vertex <> known_constant)) (PreH4 : (vertex <> 0)) (PreH5 : ((Znth vertex state_values 0) <> (-1))) (PreH6 : (vertex <= variable_count)) (PreH7 : (0 < vertex)) (PreH8 : (known_constant = (variable_count + 1 ))) (PreH9 : (1 <= variable_count)) (PreH10 : (variable_count <= 100000)) (PreH11 : (1 <= instruction_count)) (PreH12 : (instruction_count <= 100000)) (PreH13 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH14 : (1 <= start)) (PreH15 : (start <= variable_count)) (PreH16 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH19 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH20 : (ClassifiedVariables variable_count expr_values state_values )) (PreH21 : (0 <= answer)) (PreH22 : (answer <= variable_count)) (PreH23 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH24 : (0 <= vertex)) (PreH25 : (vertex <= known_constant)) (PreH26 : (0 <= depth)) (PreH27 : (depth <= variable_count)) (PreH28 : (0 <= parity)) (PreH29 : (parity <= 1)) (PreH30 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (((-2) - parity ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((-2) - parity )) ”
.

Definition minimum_unknown_count_safety_wit_63 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) < (-1))) (PreH2 : ((Znth vertex state_values 0) <> 1)) (PreH3 : (vertex <> known_constant)) (PreH4 : (vertex <> 0)) (PreH5 : ((Znth vertex state_values 0) <> (-1))) (PreH6 : (vertex <= variable_count)) (PreH7 : (0 < vertex)) (PreH8 : (known_constant = (variable_count + 1 ))) (PreH9 : (1 <= variable_count)) (PreH10 : (variable_count <= 100000)) (PreH11 : (1 <= instruction_count)) (PreH12 : (instruction_count <= 100000)) (PreH13 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH14 : (1 <= start)) (PreH15 : (start <= variable_count)) (PreH16 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH19 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH20 : (ClassifiedVariables variable_count expr_values state_values )) (PreH21 : (0 <= answer)) (PreH22 : (answer <= variable_count)) (PreH23 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH24 : (0 <= vertex)) (PreH25 : (vertex <= known_constant)) (PreH26 : (0 <= depth)) (PreH27 : (depth <= variable_count)) (PreH28 : (0 <= parity)) (PreH29 : (parity <= 1)) (PreH30 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (2 <> (INT_MIN)) ”
.

Definition minimum_unknown_count_safety_wit_64 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) < (-1))) (PreH2 : ((Znth vertex state_values 0) <> 1)) (PreH3 : (vertex <> known_constant)) (PreH4 : (vertex <> 0)) (PreH5 : ((Znth vertex state_values 0) <> (-1))) (PreH6 : (vertex <= variable_count)) (PreH7 : (0 < vertex)) (PreH8 : (known_constant = (variable_count + 1 ))) (PreH9 : (1 <= variable_count)) (PreH10 : (variable_count <= 100000)) (PreH11 : (1 <= instruction_count)) (PreH12 : (instruction_count <= 100000)) (PreH13 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH14 : (1 <= start)) (PreH15 : (start <= variable_count)) (PreH16 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH19 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH20 : (ClassifiedVariables variable_count expr_values state_values )) (PreH21 : (0 <= answer)) (PreH22 : (answer <= variable_count)) (PreH23 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH24 : (0 <= vertex)) (PreH25 : (vertex <= known_constant)) (PreH26 : (0 <= depth)) (PreH27 : (depth <= variable_count)) (PreH28 : (0 <= parity)) (PreH29 : (parity <= 1)) (PreH30 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition minimum_unknown_count_safety_wit_65 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) <> ((-2) - parity ))) (PreH2 : ((Znth vertex state_values 0) < (-1))) (PreH3 : ((Znth vertex state_values 0) <> 1)) (PreH4 : (vertex <> known_constant)) (PreH5 : (vertex <> 0)) (PreH6 : ((Znth vertex state_values 0) <> (-1))) (PreH7 : (vertex <= variable_count)) (PreH8 : (0 < vertex)) (PreH9 : (known_constant = (variable_count + 1 ))) (PreH10 : (1 <= variable_count)) (PreH11 : (variable_count <= 100000)) (PreH12 : (1 <= instruction_count)) (PreH13 : (instruction_count <= 100000)) (PreH14 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH15 : (1 <= start)) (PreH16 : (start <= variable_count)) (PreH17 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH19 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH20 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH21 : (ClassifiedVariables variable_count expr_values state_values )) (PreH22 : (0 <= answer)) (PreH23 : (answer <= variable_count)) (PreH24 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH25 : (0 <= vertex)) (PreH26 : (vertex <= known_constant)) (PreH27 : (0 <= depth)) (PreH28 : (depth <= variable_count)) (PreH29 : (0 <= parity)) (PreH30 : (parity <= 1)) (PreH31 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "state" ) )) # Int  |-> (Znth vertex state_values 0))
  **  ((( &( "forced_unknown" ) )) # Int  |-> 0)
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_66 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= depth)) (PreH18 : (depth <= variable_count)) (PreH19 : (0 <= forced_unknown)) (PreH20 : (forced_unknown <= 1)) (PreH21 : (0 <= vertex)) (PreH22 : (vertex <= known_constant)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH26 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH27 : (0 < depth)) (PreH28 : ((Znth 0 path_values 0) = start)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_67 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= depth)) (PreH18 : (depth <= variable_count)) (PreH19 : (0 <= forced_unknown)) (PreH20 : (forced_unknown <= 1)) (PreH21 : (0 <= vertex)) (PreH22 : (vertex <= known_constant)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH26 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH27 : (0 <= (Znth start state_values 0))) (PreH28 : (depth = 0)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition minimum_unknown_count_safety_wit_68 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 >= depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_69 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 <= (Znth start state_values 0))) (PreH29 : (depth = 0)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ False ”
.

Definition minimum_unknown_count_safety_wit_70 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((depth - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (depth - 1 )) ”
.

Definition minimum_unknown_count_safety_wit_71 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> depth)
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_72 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) ((Znth (depth - 1 ) path_values 0)) (forced_unknown) (state_values)) )
  **  (IntArray.full path variable_count path_values )
  **  ((( &( "path_vertex" ) )) # Int  |-> (Znth (depth - 1 ) path_values 0))
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  ((( &( "depth" ) )) # Int  |-> (depth - 1 ))
  **  ((( &( "forced_unknown" ) )) # Int  |-> forced_unknown)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "parity" ) )) # Int  |-> parity)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
|--
  “ ((answer + forced_unknown ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (answer + forced_unknown )) ”
.

Definition minimum_unknown_count_safety_wit_73 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 >= depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 <= (Znth start state_values 0))) (PreH29 : (depth = 0)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_74 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 >= depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 <= (Znth start state_values 0))) (PreH29 : (depth = 0)),
  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_safety_wit_75 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) <> (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((start + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (start + 1 )) ”
.

Definition minimum_unknown_count_safety_wit_76 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) <> (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  ((( &( "variable_count" ) )) # Int  |-> variable_count)
  **  ((( &( "instruction_count" ) )) # Int  |-> instruction_count)
  **  ((( &( "destinations" ) )) # Ptr  |-> destinations)
  **  ((( &( "operands" ) )) # Ptr  |-> operands)
  **  ((( &( "expressions" ) )) # Ptr  |-> expressions)
  **  ((( &( "states" ) )) # Ptr  |-> states)
  **  ((( &( "path" ) )) # Ptr  |-> path)
  **  ((( &( "known_constant" ) )) # Int  |-> known_constant)
  **  ((( &( "start" ) )) # Int  |-> start)
  **  ((( &( "answer" ) )) # Int  |-> answer)
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition minimum_unknown_count_entail_wit_1 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (initial_expressions: (@list Z)) (initial_states: (@list Z)) (initial_path: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z)  (PreH1 : (1 <= variable_count)) (PreH2 : (variable_count <= 100000)) (PreH3 : (1 <= instruction_count)) (PreH4 : (instruction_count <= 100000)) (PreH5 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) initial_expressions )
  **  (IntArray.full states (variable_count + 1 ) initial_states )
  **  (IntArray.full path variable_count initial_path )
|--
  EX (expr_values: (@list Z))  (state_values: (@list Z))  (path_values: (@list Z)) ,
  “ ((variable_count + 1 ) = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < 1)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1)))) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (initial_expressions: (@list Z)) (initial_states: (@list Z)) (variable_count: Z) (instruction_count: Z)  (PreH1 : (1 <= variable_count)) (PreH2 : (variable_count <= 100000)) (PreH3 : (1 <= instruction_count)) (PreH4 : (instruction_count <= 100000)) (PreH5 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))),
  TT && emp 
|--
  “ forall (node : Z), (((1 <= node) /\ (node < 1)) -> (((Znth node initial_expressions 0) = node) /\ ((Znth node initial_states 0) = (-1)))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_1_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (initial_expressions: (@list Z)) (initial_states: (@list Z)) (variable_count: Z) (instruction_count: Z)  (PreH1 : (1 <= variable_count)) (PreH2 : (variable_count <= 100000)) (PreH3 : (1 <= instruction_count)) (PreH4 : (instruction_count <= 100000)) (PreH5 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))),
  forall (node : Z), (((1 <= node) /\ (node < 1)) -> (((Znth node initial_expressions 0) = node) /\ ((Znth node initial_states 0) = (-1))))
.

Definition minimum_unknown_count_entail_wit_2 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (index) ((-1)) (state_values)) )
  **  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= (index + 1 )) ”
  &&  “ ((index + 1 ) <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < (index + 1 ))) -> (((Znth node expr_values_2 0) = node) /\ ((Znth node state_values_2 0) = (-1)))) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  TT && emp 
|--
  “ forall (node : Z), (((1 <= node) /\ (node < (index + 1 ))) -> (((Znth node ((@replace_Znth Z) (index) (index) (expr_values)) 0) = node) /\ ((Znth node ((@replace_Znth Z) (index) ((-1)) (state_values)) 0) = (-1)))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_2_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  forall (node : Z), (((1 <= node) /\ (node < (index + 1 ))) -> (((Znth node ((@replace_Znth Z) (index) (index) (expr_values)) 0) = node) /\ ((Znth node ((@replace_Znth Z) (index) ((-1)) (state_values)) 0) = (-1))))
.

Definition minimum_unknown_count_entail_wit_3 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values_2 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count 0 targets encoded expr_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  TT && emp 
|--
  “ (RepresentsAssignments variable_count 0 targets encoded expr_values ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_3_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (RepresentsAssignments variable_count 0 targets encoded expr_values )
.

Definition minimum_unknown_count_entail_wit_3_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))
.

Definition minimum_unknown_count_entail_wit_3_split_goal_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))
.

Definition minimum_unknown_count_entail_wit_4_1 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values_2 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded expr_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  TT && emp 
|--
  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) 0) <= known_constant))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_4_1_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) )
.

Definition minimum_unknown_count_entail_wit_4_1_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth (Znth step encoded 0) expr_values 0)) (expr_values)) 0) <= known_constant)))
.

Definition minimum_unknown_count_entail_wit_4_2 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values_2 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded expr_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  TT && emp 
|--
  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) 0) <= known_constant))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_4_2_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) )
.

Definition minimum_unknown_count_entail_wit_4_2_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((-(Znth (-(Znth step encoded 0)) expr_values 0))) (expr_values)) 0) <= known_constant)))
.

Definition minimum_unknown_count_entail_wit_4_3 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values_2 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded expr_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  TT && emp 
|--
  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0) <= known_constant))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_4_3_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
.

Definition minimum_unknown_count_entail_wit_4_3_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0) <= known_constant)))
.

Definition minimum_unknown_count_entail_wit_4_4 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values_2 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded expr_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  TT && emp 
|--
  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0) <= known_constant))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_4_4_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
.

Definition minimum_unknown_count_entail_wit_4_4_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0) <= known_constant)))
.

Definition minimum_unknown_count_entail_wit_4_5 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= (step + 1 )) ”
  &&  “ ((step + 1 ) <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values_2 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded expr_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  TT && emp 
|--
  “ (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0) <= known_constant))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_4_5_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (RepresentsAssignments variable_count (step + 1 ) targets encoded ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) )
.

Definition minimum_unknown_count_entail_wit_4_5_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0)) /\ ((Znth node ((@replace_Znth Z) ((Znth step targets 0)) ((Znth step encoded 0)) (expr_values)) 0) <= known_constant)))
.

Definition minimum_unknown_count_entail_wit_5 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < 1)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= variable_count) ”
  &&  “ (0 = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  TT && emp 
|--
  “ (0 = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < 1)) -> (0 <= (Znth node state_values 0))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_5_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (0 = (ClassifiedUnknownCount (variable_count) (state_values)))
.

Definition minimum_unknown_count_entail_wit_5_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (ClassifiedVariables variable_count expr_values state_values )
.

Definition minimum_unknown_count_entail_wit_5_split_goal_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (RepresentsAssignments variable_count instruction_count targets encoded expr_values )
.

Definition minimum_unknown_count_entail_wit_5_split_goal_4 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))
.

Definition minimum_unknown_count_entail_wit_5_split_goal_5 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step >= instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  forall (node : Z), (((1 <= node) /\ (node < 1)) -> (0 <= (Znth node state_values 0)))
.

Definition minimum_unknown_count_entail_wit_6 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) = (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= start) ”
  &&  “ (start <= known_constant) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start start 0 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) = (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  TT && emp 
|--
  “ (CurrentDependencyWalk variable_count start start 0 0 expr_values state_values path_values ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_6_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) = (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (CurrentDependencyWalk variable_count start start 0 0 expr_values state_values path_values )
.

Definition minimum_unknown_count_entail_wit_6_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) = (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))
.

Definition minimum_unknown_count_entail_wit_7 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) = (-1))) (PreH2 : (vertex <= variable_count)) (PreH3 : (0 < vertex)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (1 <= start)) (PreH11 : (start <= variable_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH15 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH16 : (ClassifiedVariables variable_count expr_values state_values )) (PreH17 : (0 <= answer)) (PreH18 : (answer <= variable_count)) (PreH19 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH20 : (0 <= vertex)) (PreH21 : (vertex <= known_constant)) (PreH22 : (0 <= depth)) (PreH23 : (depth <= variable_count)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start vertex depth parity expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex <= variable_count) ”
  &&  “ ((Znth vertex state_values_2 0) = (-1)) ”
  &&  “ (depth < variable_count) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) = (-1))) (PreH2 : (vertex <= variable_count)) (PreH3 : (0 < vertex)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (1 <= start)) (PreH11 : (start <= variable_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH15 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH16 : (ClassifiedVariables variable_count expr_values state_values )) (PreH17 : (0 <= answer)) (PreH18 : (answer <= variable_count)) (PreH19 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH20 : (0 <= vertex)) (PreH21 : (vertex <= known_constant)) (PreH22 : (0 <= depth)) (PreH23 : (depth <= variable_count)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  TT && emp 
|--
  “ (depth < variable_count) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_7_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) = (-1))) (PreH2 : (vertex <= variable_count)) (PreH3 : (0 < vertex)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (1 <= start)) (PreH11 : (start <= variable_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH15 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH16 : (ClassifiedVariables variable_count expr_values state_values )) (PreH17 : (0 <= answer)) (PreH18 : (answer <= variable_count)) (PreH19 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH20 : (0 <= vertex)) (PreH21 : (vertex <= known_constant)) (PreH22 : (0 <= depth)) (PreH23 : (depth <= variable_count)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (depth < variable_count)
.

Definition minimum_unknown_count_entail_wit_8_1 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= (-(Znth vertex expr_values 0))) ”
  &&  “ ((-(Znth vertex expr_values 0)) <= known_constant) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= variable_count) ”
  &&  “ (0 <= (1 - parity )) ”
  &&  “ ((1 - parity ) <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start (-(Znth vertex expr_values 0)) (depth + 1 ) (1 - parity ) expr_values_2 state_values_2 path_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  TT && emp 
|--
  “ (CurrentDependencyWalk variable_count start (-(Znth vertex expr_values 0)) (depth + 1 ) (1 - parity ) expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) ((@replace_Znth Z) (depth) (vertex) (path_values)) ) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values))))) ”
  &&  “ (ClassifiedVariables variable_count expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0)) /\ ((Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0) <= 1))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_8_1_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (CurrentDependencyWalk variable_count start (-(Znth vertex expr_values 0)) (depth + 1 ) (1 - parity ) expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) ((@replace_Znth Z) (depth) (vertex) (path_values)) )
.

Definition minimum_unknown_count_entail_wit_8_1_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (answer = (ClassifiedUnknownCount (variable_count) (((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)))))
.

Definition minimum_unknown_count_entail_wit_8_1_split_goal_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (ClassifiedVariables variable_count expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
.

Definition minimum_unknown_count_entail_wit_8_1_split_goal_4 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0)) /\ ((Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0) <= 1)))
.

Definition minimum_unknown_count_entail_wit_8_1_split_goal_5 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) < 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0)))
.

Definition minimum_unknown_count_entail_wit_8_2 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= (Znth vertex expr_values 0)) ”
  &&  “ ((Znth vertex expr_values 0) <= known_constant) ”
  &&  “ (0 <= (depth + 1 )) ”
  &&  “ ((depth + 1 ) <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start (Znth vertex expr_values 0) (depth + 1 ) parity expr_values_2 state_values_2 path_values_2 ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  TT && emp 
|--
  “ (CurrentDependencyWalk variable_count start (Znth vertex expr_values 0) (depth + 1 ) parity expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) ((@replace_Znth Z) (depth) (vertex) (path_values)) ) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values))))) ”
  &&  “ (ClassifiedVariables variable_count expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) ) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0)) /\ ((Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0) <= 1))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_8_2_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (CurrentDependencyWalk variable_count start (Znth vertex expr_values 0) (depth + 1 ) parity expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) ((@replace_Znth Z) (depth) (vertex) (path_values)) )
.

Definition minimum_unknown_count_entail_wit_8_2_split_goal_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (answer = (ClassifiedUnknownCount (variable_count) (((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)))))
.

Definition minimum_unknown_count_entail_wit_8_2_split_goal_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  (ClassifiedVariables variable_count expr_values ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
.

Definition minimum_unknown_count_entail_wit_8_2_split_goal_4 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0)) /\ ((Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0) <= 1)))
.

Definition minimum_unknown_count_entail_wit_8_2_split_goal_5 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex expr_values 0) >= 0)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= vertex)) (PreH19 : (vertex <= known_constant)) (PreH20 : (0 <= depth)) (PreH21 : (depth <= variable_count)) (PreH22 : (0 <= parity)) (PreH23 : (parity <= 1)) (PreH24 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH25 : (1 <= vertex)) (PreH26 : (vertex <= variable_count)) (PreH27 : ((Znth vertex state_values 0) = (-1))) (PreH28 : (depth < variable_count)),
  forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) 0)))
.

Definition minimum_unknown_count_entail_wit_9_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex = 0)) (PreH2 : (0 >= vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 1 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 1 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ (depth = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_9_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) = 1)) (PreH2 : (vertex <> known_constant)) (PreH3 : (vertex <> 0)) (PreH4 : ((Znth vertex state_values 0) <> (-1))) (PreH5 : (vertex <= variable_count)) (PreH6 : (0 < vertex)) (PreH7 : (known_constant = (variable_count + 1 ))) (PreH8 : (1 <= variable_count)) (PreH9 : (variable_count <= 100000)) (PreH10 : (1 <= instruction_count)) (PreH11 : (instruction_count <= 100000)) (PreH12 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH13 : (1 <= start)) (PreH14 : (start <= variable_count)) (PreH15 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH18 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH19 : (ClassifiedVariables variable_count expr_values state_values )) (PreH20 : (0 <= answer)) (PreH21 : (answer <= variable_count)) (PreH22 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH23 : (0 <= vertex)) (PreH24 : (vertex <= known_constant)) (PreH25 : (0 <= depth)) (PreH26 : (depth <= variable_count)) (PreH27 : (0 <= parity)) (PreH28 : (parity <= 1)) (PreH29 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 1 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 1 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ (depth = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_9_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) <> ((-2) - parity ))) (PreH2 : ((Znth vertex state_values 0) < (-1))) (PreH3 : ((Znth vertex state_values 0) <> 1)) (PreH4 : (vertex <> known_constant)) (PreH5 : (vertex <> 0)) (PreH6 : ((Znth vertex state_values 0) <> (-1))) (PreH7 : (vertex <= variable_count)) (PreH8 : (0 < vertex)) (PreH9 : (known_constant = (variable_count + 1 ))) (PreH10 : (1 <= variable_count)) (PreH11 : (variable_count <= 100000)) (PreH12 : (1 <= instruction_count)) (PreH13 : (instruction_count <= 100000)) (PreH14 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH15 : (1 <= start)) (PreH16 : (start <= variable_count)) (PreH17 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH19 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH20 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH21 : (ClassifiedVariables variable_count expr_values state_values )) (PreH22 : (0 <= answer)) (PreH23 : (answer <= variable_count)) (PreH24 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH25 : (0 <= vertex)) (PreH26 : (vertex <= known_constant)) (PreH27 : (0 <= depth)) (PreH28 : (depth <= variable_count)) (PreH29 : (0 <= parity)) (PreH30 : (parity <= 1)) (PreH31 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 1 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 1) ”
  &&  “ (1 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 1 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ (depth = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_9_4 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) >= (-1))) (PreH2 : ((Znth vertex state_values 0) <> 1)) (PreH3 : (vertex <> known_constant)) (PreH4 : (vertex <> 0)) (PreH5 : ((Znth vertex state_values 0) <> (-1))) (PreH6 : (vertex <= variable_count)) (PreH7 : (0 < vertex)) (PreH8 : (known_constant = (variable_count + 1 ))) (PreH9 : (1 <= variable_count)) (PreH10 : (variable_count <= 100000)) (PreH11 : (1 <= instruction_count)) (PreH12 : (instruction_count <= 100000)) (PreH13 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH14 : (1 <= start)) (PreH15 : (start <= variable_count)) (PreH16 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH17 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH19 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH20 : (ClassifiedVariables variable_count expr_values state_values )) (PreH21 : (0 <= answer)) (PreH22 : (answer <= variable_count)) (PreH23 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH24 : (0 <= vertex)) (PreH25 : (vertex <= known_constant)) (PreH26 : (0 <= depth)) (PreH27 : (depth <= variable_count)) (PreH28 : (0 <= parity)) (PreH29 : (parity <= 1)) (PreH30 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ (depth = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_9_5 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : ((Znth vertex state_values 0) = ((-2) - parity ))) (PreH2 : ((Znth vertex state_values 0) < (-1))) (PreH3 : ((Znth vertex state_values 0) <> 1)) (PreH4 : (vertex <> known_constant)) (PreH5 : (vertex <> 0)) (PreH6 : ((Znth vertex state_values 0) <> (-1))) (PreH7 : (vertex <= variable_count)) (PreH8 : (0 < vertex)) (PreH9 : (known_constant = (variable_count + 1 ))) (PreH10 : (1 <= variable_count)) (PreH11 : (variable_count <= 100000)) (PreH12 : (1 <= instruction_count)) (PreH13 : (instruction_count <= 100000)) (PreH14 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH15 : (1 <= start)) (PreH16 : (start <= variable_count)) (PreH17 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH18 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH19 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH20 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH21 : (ClassifiedVariables variable_count expr_values state_values )) (PreH22 : (0 <= answer)) (PreH23 : (answer <= variable_count)) (PreH24 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH25 : (0 <= vertex)) (PreH26 : (vertex <= known_constant)) (PreH27 : (0 <= depth)) (PreH28 : (depth <= variable_count)) (PreH29 : (0 <= parity)) (PreH30 : (parity <= 1)) (PreH31 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ (depth = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_9_6 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex = known_constant)) (PreH2 : (vertex <> 0)) (PreH3 : (vertex > variable_count)) (PreH4 : (0 < vertex)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (1 <= start)) (PreH12 : (start <= variable_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH16 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH17 : (ClassifiedVariables variable_count expr_values state_values )) (PreH18 : (0 <= answer)) (PreH19 : (answer <= variable_count)) (PreH20 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH21 : (0 <= vertex)) (PreH22 : (vertex <= known_constant)) (PreH23 : (0 <= depth)) (PreH24 : (depth <= variable_count)) (PreH25 : (0 <= parity)) (PreH26 : (parity <= 1)) (PreH27 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth 0 expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ (depth = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_10 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) ((Znth (depth - 1 ) path_values 0)) (forced_unknown) (state_values)) )
  **  (IntArray.full path variable_count path_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
|--
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= (answer + forced_unknown )) ”
  &&  “ ((answer + forced_unknown ) <= variable_count) ”
  &&  “ ((answer + forced_unknown ) = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= (depth - 1 )) ”
  &&  “ ((depth - 1 ) <= variable_count) ”
  &&  “ (0 <= forced_unknown) ”
  &&  “ (forced_unknown <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < (depth - 1 ))) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count (depth - 1 ) forced_unknown expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 < (depth - 1 )) ”
  &&  “ ((Znth 0 path_values_2 0) = start) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
  ||
  (EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= (answer + forced_unknown )) ”
  &&  “ ((answer + forced_unknown ) <= variable_count) ”
  &&  “ ((answer + forced_unknown ) = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  “ (0 <= (depth - 1 )) ”
  &&  “ ((depth - 1 ) <= variable_count) ”
  &&  “ (0 <= forced_unknown) ”
  &&  “ (forced_unknown <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < (depth - 1 ))) -> ((1 <= (Znth slot path_values_2 0)) /\ ((Znth slot path_values_2 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count (depth - 1 ) forced_unknown expr_values_2 state_values_2 path_values_2 ) ”
  &&  “ (0 <= (Znth start state_values_2 0)) ”
  &&  “ ((depth - 1 ) = 0) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 ))
.

Definition minimum_unknown_count_entail_wit_11_1 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 >= depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 <= (Znth start state_values 0))) (PreH29 : (depth = 0)),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < (start + 1 ))) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 >= depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 <= (Znth start state_values 0))) (PreH29 : (depth = 0)),
  TT && emp 
|--
  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_11_1_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 >= depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 <= (Znth start state_values 0))) (PreH29 : (depth = 0)),
  forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))
.

Definition minimum_unknown_count_entail_wit_11_2 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) <> (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= (start + 1 )) ”
  &&  “ ((start + 1 ) <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < (start + 1 ))) -> (0 <= (Znth node state_values_2 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values_2 0)) /\ ((Znth node expr_values_2 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values_2 0)) /\ ((Znth node state_values_2 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values_2 ) ”
  &&  “ (ClassifiedVariables variable_count expr_values_2 state_values_2 ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values_2))) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) <> (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  TT && emp 
|--
  “ forall (node : Z), (((1 <= node) /\ (node < (start + 1 ))) -> (0 <= (Znth node state_values 0))) ”
  &&  emp
).

Definition minimum_unknown_count_entail_wit_11_2_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : ((Znth start state_values 0) <> (-1))) (PreH2 : (start <= variable_count)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= (variable_count + 1 ))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  forall (node : Z), (((1 <= node) /\ (node < (start + 1 ))) -> (0 <= (Znth node state_values 0)))
.

Definition minimum_unknown_count_return_wit_1 :=
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : (start > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  EX (expr_values_2: (@list Z))  (state_values_2: (@list Z))  (path_values_2: (@list Z)) ,
  “ (MinimumUnknownFixedPoint variable_count instruction_count targets encoded answer ) ”
  &&  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values_2 )
  **  (IntArray.full states (variable_count + 1 ) state_values_2 )
  **  (IntArray.full path variable_count path_values_2 )
) \/
(
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : (start > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  TT && emp 
|--
  “ (MinimumUnknownFixedPoint variable_count instruction_count targets encoded answer ) ”
  &&  emp
).

Definition minimum_unknown_count_return_wit_1_split_goal_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : (start > variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (MinimumUnknownFixedPoint variable_count instruction_count targets encoded answer )
.

Definition minimum_unknown_count_partial_solve_wit_1 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (index <= variable_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= index) ”
  &&  “ (index <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1)))) ”
  &&  (((expressions + (index * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i expressions index 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_2 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (index: Z)  (PreH1 : (index <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= index)) (PreH9 : (index <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1))))),
  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (index <= variable_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= index) ”
  &&  “ (index <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < index)) -> (((Znth node expr_values 0) = node) /\ ((Znth node state_values 0) = (-1)))) ”
  &&  (((states + (index * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i states index 0 (variable_count + 1 ) state_values )
  **  (IntArray.full expressions (variable_count + 1 ) ((@replace_Znth Z) (index) (index) (expr_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_3 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step < instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((destinations + (step * sizeof(INT)))) # Int  |-> (Znth step targets 0))
  **  (IntArray.missing_i destinations step 0 instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_4 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : (step < instruction_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (0 <= step)) (PreH9 : (step <= instruction_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH12 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((operands + (step * sizeof(INT)))) # Int  |-> (Znth step encoded 0))
  **  (IntArray.missing_i operands step 0 instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_5 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) <= variable_count) ”
  &&  “ (0 < (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((Znth step encoded 0) * sizeof(INT)))) # Int  |-> (Znth (Znth step encoded 0) expr_values 0))
  **  (IntArray.missing_i expressions (Znth step encoded 0) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_6 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) <= variable_count)) (PreH2 : (0 < (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) <= variable_count) ”
  &&  “ (0 < (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((Znth step targets 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i expressions (Znth step targets 0) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_7 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) < 0) ”
  &&  “ ((-variable_count) <= (Znth step encoded 0)) ”
  &&  “ (0 >= (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((-(Znth step encoded 0)) * sizeof(INT)))) # Int  |-> (Znth (-(Znth step encoded 0)) expr_values 0))
  **  (IntArray.missing_i expressions (-(Znth step encoded 0)) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_8 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) < 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) < 0) ”
  &&  “ ((-variable_count) <= (Znth step encoded 0)) ”
  &&  “ (0 >= (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((Znth step targets 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i expressions (Znth step targets 0) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_9 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((-variable_count) > (Znth step encoded 0))) (PreH2 : (0 >= (Znth step encoded 0))) (PreH3 : (step < instruction_count)) (PreH4 : (known_constant = (variable_count + 1 ))) (PreH5 : (1 <= variable_count)) (PreH6 : (variable_count <= 100000)) (PreH7 : (1 <= instruction_count)) (PreH8 : (instruction_count <= 100000)) (PreH9 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH10 : (0 <= step)) (PreH11 : (step <= instruction_count)) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH14 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((-variable_count) > (Znth step encoded 0)) ”
  &&  “ (0 >= (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((Znth step targets 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i expressions (Znth step targets 0) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_10 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : (0 >= (Znth step encoded 0))) (PreH4 : (step < instruction_count)) (PreH5 : (known_constant = (variable_count + 1 ))) (PreH6 : (1 <= variable_count)) (PreH7 : (variable_count <= 100000)) (PreH8 : (1 <= instruction_count)) (PreH9 : (instruction_count <= 100000)) (PreH10 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH11 : (0 <= step)) (PreH12 : (step <= instruction_count)) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH15 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) >= 0) ”
  &&  “ ((-variable_count) <= (Znth step encoded 0)) ”
  &&  “ (0 >= (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((Znth step targets 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i expressions (Znth step targets 0) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_11 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (step: Z)  (PreH1 : ((Znth step encoded 0) >= 0)) (PreH2 : ((-variable_count) <= (Znth step encoded 0))) (PreH3 : ((Znth step encoded 0) > variable_count)) (PreH4 : (0 < (Znth step encoded 0))) (PreH5 : (step < instruction_count)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (0 <= step)) (PreH13 : (step <= instruction_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1)))) (PreH16 : (RepresentsAssignments variable_count step targets encoded expr_values )),
  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ ((Znth step encoded 0) >= 0) ”
  &&  “ ((-variable_count) <= (Znth step encoded 0)) ”
  &&  “ ((Znth step encoded 0) > variable_count) ”
  &&  “ (0 < (Znth step encoded 0)) ”
  &&  “ (step < instruction_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (0 <= step) ”
  &&  “ (step <= instruction_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> ((Znth node state_values 0) = (-1))) ”
  &&  “ (RepresentsAssignments variable_count step targets encoded expr_values ) ”
  &&  (((expressions + ((Znth step targets 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i expressions (Znth step targets 0) 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_12 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z)  (PreH1 : (start <= variable_count)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= (variable_count + 1 ))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (start <= variable_count) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= (variable_count + 1 )) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-1) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  (((states + (start * sizeof(INT)))) # Int  |-> (Znth start state_values 0))
  **  (IntArray.missing_i states start 0 (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_13 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <= variable_count)) (PreH2 : (0 < vertex)) (PreH3 : (known_constant = (variable_count + 1 ))) (PreH4 : (1 <= variable_count)) (PreH5 : (variable_count <= 100000)) (PreH6 : (1 <= instruction_count)) (PreH7 : (instruction_count <= 100000)) (PreH8 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH9 : (1 <= start)) (PreH10 : (start <= variable_count)) (PreH11 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH13 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH14 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH15 : (ClassifiedVariables variable_count expr_values state_values )) (PreH16 : (0 <= answer)) (PreH17 : (answer <= variable_count)) (PreH18 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH19 : (0 <= vertex)) (PreH20 : (vertex <= known_constant)) (PreH21 : (0 <= depth)) (PreH22 : (depth <= variable_count)) (PreH23 : (0 <= parity)) (PreH24 : (parity <= 1)) (PreH25 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (vertex <= variable_count) ”
  &&  “ (0 < vertex) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values ) ”
  &&  (((states + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex state_values 0))
  **  (IntArray.missing_i states vertex 0 (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_14 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values ) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex <= variable_count) ”
  &&  “ ((Znth vertex state_values 0) = (-1)) ”
  &&  “ (depth < variable_count) ”
  &&  (((states + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i states vertex 0 (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_15 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values ) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex <= variable_count) ”
  &&  “ ((Znth vertex state_values 0) = (-1)) ”
  &&  “ (depth < variable_count) ”
  &&  (((path + (depth * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i path depth 0 variable_count path_values )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
.

Definition minimum_unknown_count_partial_solve_wit_16 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (known_constant = (variable_count + 1 ))) (PreH2 : (1 <= variable_count)) (PreH3 : (variable_count <= 100000)) (PreH4 : (1 <= instruction_count)) (PreH5 : (instruction_count <= 100000)) (PreH6 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH7 : (1 <= start)) (PreH8 : (start <= variable_count)) (PreH9 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH10 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH12 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH13 : (ClassifiedVariables variable_count expr_values state_values )) (PreH14 : (0 <= answer)) (PreH15 : (answer <= variable_count)) (PreH16 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH17 : (0 <= vertex)) (PreH18 : (vertex <= known_constant)) (PreH19 : (0 <= depth)) (PreH20 : (depth <= variable_count)) (PreH21 : (0 <= parity)) (PreH22 : (parity <= 1)) (PreH23 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )) (PreH24 : (1 <= vertex)) (PreH25 : (vertex <= variable_count)) (PreH26 : ((Znth vertex state_values 0) = (-1))) (PreH27 : (depth < variable_count)),
  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
|--
  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values ) ”
  &&  “ (1 <= vertex) ”
  &&  “ (vertex <= variable_count) ”
  &&  “ ((Znth vertex state_values 0) = (-1)) ”
  &&  “ (depth < variable_count) ”
  &&  (((expressions + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex expr_values 0))
  **  (IntArray.missing_i expressions vertex 0 (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count ((@replace_Znth Z) (depth) (vertex) (path_values)) )
  **  (IntArray.full states (variable_count + 1 ) ((@replace_Znth Z) (vertex) (((-2) - parity )) (state_values)) )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
.

Definition minimum_unknown_count_partial_solve_wit_17 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (vertex: Z) (depth: Z) (parity: Z)  (PreH1 : (vertex <> known_constant)) (PreH2 : (vertex <> 0)) (PreH3 : ((Znth vertex state_values 0) <> (-1))) (PreH4 : (vertex <= variable_count)) (PreH5 : (0 < vertex)) (PreH6 : (known_constant = (variable_count + 1 ))) (PreH7 : (1 <= variable_count)) (PreH8 : (variable_count <= 100000)) (PreH9 : (1 <= instruction_count)) (PreH10 : (instruction_count <= 100000)) (PreH11 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH12 : (1 <= start)) (PreH13 : (start <= variable_count)) (PreH14 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH15 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH16 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH17 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH18 : (ClassifiedVariables variable_count expr_values state_values )) (PreH19 : (0 <= answer)) (PreH20 : (answer <= variable_count)) (PreH21 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= depth)) (PreH25 : (depth <= variable_count)) (PreH26 : (0 <= parity)) (PreH27 : (parity <= 1)) (PreH28 : (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values )),
  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (vertex <> known_constant) ”
  &&  “ (vertex <> 0) ”
  &&  “ ((Znth vertex state_values 0) <> (-1)) ”
  &&  “ (vertex <= variable_count) ”
  &&  “ (0 < vertex) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ (CurrentDependencyWalk variable_count start vertex depth parity expr_values state_values path_values ) ”
  &&  (((states + (vertex * sizeof(INT)))) # Int  |-> (Znth vertex state_values 0))
  **  (IntArray.missing_i states vertex 0 (variable_count + 1 ) state_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full path variable_count path_values )
.

Definition minimum_unknown_count_partial_solve_wit_18 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
|--
  “ (0 < depth) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= forced_unknown) ”
  &&  “ (forced_unknown <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values 0) = start) ”
  &&  (((path + ((depth - 1 ) * sizeof(INT)))) # Int  |-> (Znth (depth - 1 ) path_values 0))
  **  (IntArray.missing_i path (depth - 1 ) 0 variable_count path_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
.

Definition minimum_unknown_count_partial_solve_wit_19 :=
forall (targets: (@list Z)) (encoded: (@list Z)) (variable_count: Z) (instruction_count: Z) (destinations: Z) (operands: Z) (expressions: Z) (states: Z) (path: Z) (expr_values: (@list Z)) (state_values: (@list Z)) (path_values: (@list Z)) (known_constant: Z) (start: Z) (answer: Z) (depth: Z) (forced_unknown: Z) (vertex: Z) (parity: Z)  (PreH1 : (0 < depth)) (PreH2 : (known_constant = (variable_count + 1 ))) (PreH3 : (1 <= variable_count)) (PreH4 : (variable_count <= 100000)) (PreH5 : (1 <= instruction_count)) (PreH6 : (instruction_count <= 100000)) (PreH7 : forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 ))))) (PreH8 : (1 <= start)) (PreH9 : (start <= variable_count)) (PreH10 : forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0)))) (PreH11 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant)))) (PreH12 : forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1)))) (PreH13 : (RepresentsAssignments variable_count instruction_count targets encoded expr_values )) (PreH14 : (ClassifiedVariables variable_count expr_values state_values )) (PreH15 : (0 <= answer)) (PreH16 : (answer <= variable_count)) (PreH17 : (answer = (ClassifiedUnknownCount (variable_count) (state_values)))) (PreH18 : (0 <= depth)) (PreH19 : (depth <= variable_count)) (PreH20 : (0 <= forced_unknown)) (PreH21 : (forced_unknown <= 1)) (PreH22 : (0 <= vertex)) (PreH23 : (vertex <= known_constant)) (PreH24 : (0 <= parity)) (PreH25 : (parity <= 1)) (PreH26 : forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count)))) (PreH27 : (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values )) (PreH28 : (0 < depth)) (PreH29 : ((Znth 0 path_values 0) = start)),
  (IntArray.full path variable_count path_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
  **  (IntArray.full states (variable_count + 1 ) state_values )
|--
  “ (0 < depth) ”
  &&  “ (known_constant = (variable_count + 1 )) ”
  &&  “ (1 <= variable_count) ”
  &&  “ (variable_count <= 100000) ”
  &&  “ (1 <= instruction_count) ”
  &&  “ (instruction_count <= 100000) ”
  &&  “ forall (step_index : Z), (((0 <= step_index) /\ (step_index < instruction_count)) -> ((((1 <= (Znth step_index targets 0)) /\ ((Znth step_index targets 0) <= variable_count)) /\ (((-variable_count) - 1 ) <= (Znth step_index encoded 0))) /\ ((Znth step_index encoded 0) <= (variable_count + 1 )))) ”
  &&  “ (1 <= start) ”
  &&  “ (start <= variable_count) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node < start)) -> (0 <= (Znth node state_values 0))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-known_constant) <= (Znth node expr_values 0)) /\ ((Znth node expr_values 0) <= known_constant))) ”
  &&  “ forall (node : Z), (((1 <= node) /\ (node <= variable_count)) -> (((-3) <= (Znth node state_values 0)) /\ ((Znth node state_values 0) <= 1))) ”
  &&  “ (RepresentsAssignments variable_count instruction_count targets encoded expr_values ) ”
  &&  “ (ClassifiedVariables variable_count expr_values state_values ) ”
  &&  “ (0 <= answer) ”
  &&  “ (answer <= variable_count) ”
  &&  “ (answer = (ClassifiedUnknownCount (variable_count) (state_values))) ”
  &&  “ (0 <= depth) ”
  &&  “ (depth <= variable_count) ”
  &&  “ (0 <= forced_unknown) ”
  &&  “ (forced_unknown <= 1) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex <= known_constant) ”
  &&  “ (0 <= parity) ”
  &&  “ (parity <= 1) ”
  &&  “ forall (slot : Z), (((0 <= slot) /\ (slot < depth)) -> ((1 <= (Znth slot path_values 0)) /\ ((Znth slot path_values 0) <= variable_count))) ”
  &&  “ (UnwindingClassification variable_count depth forced_unknown expr_values state_values path_values ) ”
  &&  “ (0 < depth) ”
  &&  “ ((Znth 0 path_values 0) = start) ”
  &&  (((states + ((Znth (depth - 1 ) path_values 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i states (Znth (depth - 1 ) path_values 0) 0 (variable_count + 1 ) state_values )
  **  (IntArray.full path variable_count path_values )
  **  (IntArray.full destinations instruction_count targets )
  **  (IntArray.full operands instruction_count encoded )
  **  (IntArray.full expressions (variable_count + 1 ) expr_values )
.

Module Type VC_Correct.


Axiom proof_of_minimum_unknown_count_safety_wit_1 : minimum_unknown_count_safety_wit_1.
Axiom proof_of_minimum_unknown_count_safety_wit_2 : minimum_unknown_count_safety_wit_2.
Axiom proof_of_minimum_unknown_count_safety_wit_3 : minimum_unknown_count_safety_wit_3.
Axiom proof_of_minimum_unknown_count_safety_wit_4 : minimum_unknown_count_safety_wit_4.
Axiom proof_of_minimum_unknown_count_safety_wit_5 : minimum_unknown_count_safety_wit_5.
Axiom proof_of_minimum_unknown_count_safety_wit_6 : minimum_unknown_count_safety_wit_6.
Axiom proof_of_minimum_unknown_count_safety_wit_7 : minimum_unknown_count_safety_wit_7.
Axiom proof_of_minimum_unknown_count_safety_wit_8 : minimum_unknown_count_safety_wit_8.
Axiom proof_of_minimum_unknown_count_safety_wit_9 : minimum_unknown_count_safety_wit_9.
Axiom proof_of_minimum_unknown_count_safety_wit_10 : minimum_unknown_count_safety_wit_10.
Axiom proof_of_minimum_unknown_count_safety_wit_11 : minimum_unknown_count_safety_wit_11.
Axiom proof_of_minimum_unknown_count_safety_wit_12 : minimum_unknown_count_safety_wit_12.
Axiom proof_of_minimum_unknown_count_safety_wit_13 : minimum_unknown_count_safety_wit_13.
Axiom proof_of_minimum_unknown_count_safety_wit_14 : minimum_unknown_count_safety_wit_14.
Axiom proof_of_minimum_unknown_count_safety_wit_15 : minimum_unknown_count_safety_wit_15.
Axiom proof_of_minimum_unknown_count_safety_wit_16 : minimum_unknown_count_safety_wit_16.
Axiom proof_of_minimum_unknown_count_safety_wit_17 : minimum_unknown_count_safety_wit_17.
Axiom proof_of_minimum_unknown_count_safety_wit_18 : minimum_unknown_count_safety_wit_18.
Axiom proof_of_minimum_unknown_count_safety_wit_19 : minimum_unknown_count_safety_wit_19.
Axiom proof_of_minimum_unknown_count_safety_wit_20 : minimum_unknown_count_safety_wit_20.
Axiom proof_of_minimum_unknown_count_safety_wit_21 : minimum_unknown_count_safety_wit_21.
Axiom proof_of_minimum_unknown_count_safety_wit_22 : minimum_unknown_count_safety_wit_22.
Axiom proof_of_minimum_unknown_count_safety_wit_23 : minimum_unknown_count_safety_wit_23.
Axiom proof_of_minimum_unknown_count_safety_wit_24 : minimum_unknown_count_safety_wit_24.
Axiom proof_of_minimum_unknown_count_safety_wit_25 : minimum_unknown_count_safety_wit_25.
Axiom proof_of_minimum_unknown_count_safety_wit_26 : minimum_unknown_count_safety_wit_26.
Axiom proof_of_minimum_unknown_count_safety_wit_27 : minimum_unknown_count_safety_wit_27.
Axiom proof_of_minimum_unknown_count_safety_wit_28 : minimum_unknown_count_safety_wit_28.
Axiom proof_of_minimum_unknown_count_safety_wit_29 : minimum_unknown_count_safety_wit_29.
Axiom proof_of_minimum_unknown_count_safety_wit_30 : minimum_unknown_count_safety_wit_30.
Axiom proof_of_minimum_unknown_count_safety_wit_31 : minimum_unknown_count_safety_wit_31.
Axiom proof_of_minimum_unknown_count_safety_wit_32 : minimum_unknown_count_safety_wit_32.
Axiom proof_of_minimum_unknown_count_safety_wit_33 : minimum_unknown_count_safety_wit_33.
Axiom proof_of_minimum_unknown_count_safety_wit_34 : minimum_unknown_count_safety_wit_34.
Axiom proof_of_minimum_unknown_count_safety_wit_35 : minimum_unknown_count_safety_wit_35.
Axiom proof_of_minimum_unknown_count_safety_wit_36 : minimum_unknown_count_safety_wit_36.
Axiom proof_of_minimum_unknown_count_safety_wit_37 : minimum_unknown_count_safety_wit_37.
Axiom proof_of_minimum_unknown_count_safety_wit_38 : minimum_unknown_count_safety_wit_38.
Axiom proof_of_minimum_unknown_count_safety_wit_39 : minimum_unknown_count_safety_wit_39.
Axiom proof_of_minimum_unknown_count_safety_wit_40 : minimum_unknown_count_safety_wit_40.
Axiom proof_of_minimum_unknown_count_safety_wit_41 : minimum_unknown_count_safety_wit_41.
Axiom proof_of_minimum_unknown_count_safety_wit_42 : minimum_unknown_count_safety_wit_42.
Axiom proof_of_minimum_unknown_count_safety_wit_43 : minimum_unknown_count_safety_wit_43.
Axiom proof_of_minimum_unknown_count_safety_wit_44 : minimum_unknown_count_safety_wit_44.
Axiom proof_of_minimum_unknown_count_safety_wit_45 : minimum_unknown_count_safety_wit_45.
Axiom proof_of_minimum_unknown_count_safety_wit_46 : minimum_unknown_count_safety_wit_46.
Axiom proof_of_minimum_unknown_count_safety_wit_47 : minimum_unknown_count_safety_wit_47.
Axiom proof_of_minimum_unknown_count_safety_wit_48 : minimum_unknown_count_safety_wit_48.
Axiom proof_of_minimum_unknown_count_safety_wit_49 : minimum_unknown_count_safety_wit_49.
Axiom proof_of_minimum_unknown_count_safety_wit_50 : minimum_unknown_count_safety_wit_50.
Axiom proof_of_minimum_unknown_count_safety_wit_51 : minimum_unknown_count_safety_wit_51.
Axiom proof_of_minimum_unknown_count_safety_wit_52 : minimum_unknown_count_safety_wit_52.
Axiom proof_of_minimum_unknown_count_safety_wit_53 : minimum_unknown_count_safety_wit_53.
Axiom proof_of_minimum_unknown_count_safety_wit_54 : minimum_unknown_count_safety_wit_54.
Axiom proof_of_minimum_unknown_count_safety_wit_55 : minimum_unknown_count_safety_wit_55.
Axiom proof_of_minimum_unknown_count_safety_wit_56 : minimum_unknown_count_safety_wit_56.
Axiom proof_of_minimum_unknown_count_safety_wit_57 : minimum_unknown_count_safety_wit_57.
Axiom proof_of_minimum_unknown_count_safety_wit_58 : minimum_unknown_count_safety_wit_58.
Axiom proof_of_minimum_unknown_count_safety_wit_59 : minimum_unknown_count_safety_wit_59.
Axiom proof_of_minimum_unknown_count_safety_wit_60 : minimum_unknown_count_safety_wit_60.
Axiom proof_of_minimum_unknown_count_safety_wit_61 : minimum_unknown_count_safety_wit_61.
Axiom proof_of_minimum_unknown_count_safety_wit_62 : minimum_unknown_count_safety_wit_62.
Axiom proof_of_minimum_unknown_count_safety_wit_63 : minimum_unknown_count_safety_wit_63.
Axiom proof_of_minimum_unknown_count_safety_wit_64 : minimum_unknown_count_safety_wit_64.
Axiom proof_of_minimum_unknown_count_safety_wit_65 : minimum_unknown_count_safety_wit_65.
Axiom proof_of_minimum_unknown_count_safety_wit_66 : minimum_unknown_count_safety_wit_66.
Axiom proof_of_minimum_unknown_count_safety_wit_67 : minimum_unknown_count_safety_wit_67.
Axiom proof_of_minimum_unknown_count_safety_wit_68 : minimum_unknown_count_safety_wit_68.
Axiom proof_of_minimum_unknown_count_safety_wit_69 : minimum_unknown_count_safety_wit_69.
Axiom proof_of_minimum_unknown_count_safety_wit_70 : minimum_unknown_count_safety_wit_70.
Axiom proof_of_minimum_unknown_count_safety_wit_71 : minimum_unknown_count_safety_wit_71.
Axiom proof_of_minimum_unknown_count_safety_wit_72 : minimum_unknown_count_safety_wit_72.
Axiom proof_of_minimum_unknown_count_safety_wit_73 : minimum_unknown_count_safety_wit_73.
Axiom proof_of_minimum_unknown_count_safety_wit_74 : minimum_unknown_count_safety_wit_74.
Axiom proof_of_minimum_unknown_count_safety_wit_75 : minimum_unknown_count_safety_wit_75.
Axiom proof_of_minimum_unknown_count_safety_wit_76 : minimum_unknown_count_safety_wit_76.
Axiom proof_of_minimum_unknown_count_entail_wit_1 : minimum_unknown_count_entail_wit_1.
Axiom proof_of_minimum_unknown_count_entail_wit_2 : minimum_unknown_count_entail_wit_2.
Axiom proof_of_minimum_unknown_count_entail_wit_3 : minimum_unknown_count_entail_wit_3.
Axiom proof_of_minimum_unknown_count_entail_wit_4_1 : minimum_unknown_count_entail_wit_4_1.
Axiom proof_of_minimum_unknown_count_entail_wit_4_2 : minimum_unknown_count_entail_wit_4_2.
Axiom proof_of_minimum_unknown_count_entail_wit_4_3 : minimum_unknown_count_entail_wit_4_3.
Axiom proof_of_minimum_unknown_count_entail_wit_4_4 : minimum_unknown_count_entail_wit_4_4.
Axiom proof_of_minimum_unknown_count_entail_wit_4_5 : minimum_unknown_count_entail_wit_4_5.
Axiom proof_of_minimum_unknown_count_entail_wit_5 : minimum_unknown_count_entail_wit_5.
Axiom proof_of_minimum_unknown_count_entail_wit_6 : minimum_unknown_count_entail_wit_6.
Axiom proof_of_minimum_unknown_count_entail_wit_7 : minimum_unknown_count_entail_wit_7.
Axiom proof_of_minimum_unknown_count_entail_wit_8_1 : minimum_unknown_count_entail_wit_8_1.
Axiom proof_of_minimum_unknown_count_entail_wit_8_2 : minimum_unknown_count_entail_wit_8_2.
Axiom proof_of_minimum_unknown_count_entail_wit_9_1 : minimum_unknown_count_entail_wit_9_1.
Axiom proof_of_minimum_unknown_count_entail_wit_9_2 : minimum_unknown_count_entail_wit_9_2.
Axiom proof_of_minimum_unknown_count_entail_wit_9_3 : minimum_unknown_count_entail_wit_9_3.
Axiom proof_of_minimum_unknown_count_entail_wit_9_4 : minimum_unknown_count_entail_wit_9_4.
Axiom proof_of_minimum_unknown_count_entail_wit_9_5 : minimum_unknown_count_entail_wit_9_5.
Axiom proof_of_minimum_unknown_count_entail_wit_9_6 : minimum_unknown_count_entail_wit_9_6.
Axiom proof_of_minimum_unknown_count_entail_wit_10 : minimum_unknown_count_entail_wit_10.
Axiom proof_of_minimum_unknown_count_entail_wit_11_1 : minimum_unknown_count_entail_wit_11_1.
Axiom proof_of_minimum_unknown_count_entail_wit_11_2 : minimum_unknown_count_entail_wit_11_2.
Axiom proof_of_minimum_unknown_count_return_wit_1 : minimum_unknown_count_return_wit_1.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_1 : minimum_unknown_count_partial_solve_wit_1.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_2 : minimum_unknown_count_partial_solve_wit_2.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_3 : minimum_unknown_count_partial_solve_wit_3.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_4 : minimum_unknown_count_partial_solve_wit_4.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_5 : minimum_unknown_count_partial_solve_wit_5.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_6 : minimum_unknown_count_partial_solve_wit_6.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_7 : minimum_unknown_count_partial_solve_wit_7.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_8 : minimum_unknown_count_partial_solve_wit_8.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_9 : minimum_unknown_count_partial_solve_wit_9.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_10 : minimum_unknown_count_partial_solve_wit_10.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_11 : minimum_unknown_count_partial_solve_wit_11.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_12 : minimum_unknown_count_partial_solve_wit_12.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_13 : minimum_unknown_count_partial_solve_wit_13.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_14 : minimum_unknown_count_partial_solve_wit_14.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_15 : minimum_unknown_count_partial_solve_wit_15.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_16 : minimum_unknown_count_partial_solve_wit_16.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_17 : minimum_unknown_count_partial_solve_wit_17.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_18 : minimum_unknown_count_partial_solve_wit_18.
Axiom proof_of_minimum_unknown_count_partial_solve_wit_19 : minimum_unknown_count_partial_solve_wit_19.

End VC_Correct.
