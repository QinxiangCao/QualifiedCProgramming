From SimpleC.Verification Require Import VCPrelude.
From SimpleC.EE.QCP_demos_LLM Require Import GraphFieldOneRead3D_c_program.
From SimpleC.Verification Require Import array3_strategy_goal.
From SimpleC.Verification Require Import array3_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import GraphFieldOneRead3D_c_program_spec.
Import GraphFieldOneRead3D_c_program_spec.ProgramPredicates.
Import naive_C_Rules.
Local Open Scope sac_scope.

(*----- Function touch_graph_one_read -----*)

Definition touch_graph_one_read_safety_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_one_read_safety_wit_2 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_one_read_safety_wit_3 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  ((( &( "value" ) )) # Int  |->_)
  **  ((( &( "box" ) )) # Ptr  |-> box)
  **  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition touch_graph_one_read_return_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )
|--
  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )
.

Definition touch_graph_one_read_partial_solve_wit_1 :=
forall (cubes: (@list (@list (@list Z)))) (box: Z)  `(Inhabited (@list (@list Z))) `(Inhabited (@list Z)) (PreH1 : (((@Zlength (@list (@list Z))) (cubes)) = 2)),
  (IntArray3.full &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 2 3 4 cubes )
|--
  “ (((@Zlength (@list (@list Z))) (cubes)) = 2) ”
  &&  (((((&(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") + (0 * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))) + (0 * sizeof(INT)))) # Int  |-> ((@Znth Z) (0) ((Znth 0 (Znth 0 cubes inhabitant) inhabitant)) (0)))
  **  (IntArray.missing_i ((&(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") + (0 * (3 * (4 * sizeof(INT))))) + (0 * (4 * sizeof(INT)))) 0 0 4 (Znth 0 (Znth 0 cubes inhabitant) inhabitant) )
  **  (IntArray2.missing_i (&(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") + (0 * (3 * (4 * sizeof(INT))))) 0 0 3 4 (Znth 0 cubes inhabitant) )
  **  (IntArray3.missing_i &(((RE_const (box) (FET_struct "GraphBox"))) ->ₛ "graph") 0 0 2 3 4 cubes )
.

Module Type VC_Correct.

Include array3_Strategy_Correct.
Include array2_Strategy_Correct.

Axiom proof_of_touch_graph_one_read_safety_wit_1 : touch_graph_one_read_safety_wit_1.
Axiom proof_of_touch_graph_one_read_safety_wit_2 : touch_graph_one_read_safety_wit_2.
Axiom proof_of_touch_graph_one_read_safety_wit_3 : touch_graph_one_read_safety_wit_3.
Axiom proof_of_touch_graph_one_read_return_wit_1 : touch_graph_one_read_return_wit_1.
Axiom proof_of_touch_graph_one_read_partial_solve_wit_1 : touch_graph_one_read_partial_solve_wit_1.

End VC_Correct.
