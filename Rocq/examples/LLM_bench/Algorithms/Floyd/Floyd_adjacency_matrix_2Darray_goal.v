From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib.
Require Import Algorithms.Floyd.Floyd.
Require Import SimpleC.EE.LLM_bench.Algorithms.Floyd.Floyd_adjacency_matrix_lib.
Import FloydGraph.
Import FloydAdjacencyMatrix2Darray.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.
From SimpleC.Verification Require Import array2_strategy_goal.
From SimpleC.Verification Require Import array2_strategy_proof.
From SimpleC.Verification Require Import int_ptr_array2_strategy_goal.
From SimpleC.Verification Require Import int_ptr_array2_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import graph_matrix_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import graph_matrix_strategy_proof.

Module Specs.
Module floyd_adjacency_matrix_2Darray.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  * i32.[10]], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32;  * i32.[10]], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  * i32.[10]], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
HoareFun ([i32;  * i32.[10]], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.
End floyd_adjacency_matrix_2Darray.
End Specs.

Module FnPtrSpec.
Module floyd_adjacency_matrix_2Darray.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "floyd_adjacency_matrix_2Darray" ) ) Specs.floyd_adjacency_matrix_2Darray.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "floyd_adjacency_matrix_2Darray" ) ) Specs.floyd_adjacency_matrix_2Darray.high_level_spec.
End floyd_adjacency_matrix_2Darray.
End FnPtrSpec.

(*----- Function floyd_adjacency_matrix_2Darray -----*)

Definition floyd_adjacency_matrix_2Darray_safety_wit_1 :=
forall (g: G) (dist0: (@list (@list Z))) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z)  (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_3 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_4 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH13 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_5 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH14 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_6 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ”
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ”
).

Definition floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_6_split_goal_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_7 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ”
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ”
).

Definition floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) <= INT_MAX) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_7_split_goal_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((INT_MIN) <= (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_8 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ((Znth i dist_j inhabitant)))) (dist_j)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_9 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ((Znth i dist_j inhabitant)))) (dist_j)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_10 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_11 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_12 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH14 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_13 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH14 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_14 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) >= ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_15 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) >= ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_16 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_17 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_18 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition floyd_adjacency_matrix_2Darray_safety_wit_19 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_2Darray_entail_wit_1 :=
(
forall (g: G) (dist0: (@list (@list Z))) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X )),
  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )
|--
  EX (dist_k: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (0)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
) \/
(
forall (g: G) (dist0: (@list (@list Z))) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X )),
  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )
|--
  EX (dist_k: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (0)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_2 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
|--
  EX (dist_i: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (0)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_i ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (0)) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_2_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (0)) X )
.

Definition floyd_adjacency_matrix_2Darray_entail_wit_3 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
|--
  EX (dist_j: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (0)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (0)) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_3_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (0)) X )
.

Definition floyd_adjacency_matrix_2Darray_entail_wit_4_1 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ((Znth i dist_j inhabitant)))) (dist_j)) )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 ((@replace_Znth (@list Z)) (i) (((@replace_Znth Z) (j) ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) )) ((Znth i dist_j inhabitant)))) (dist_j)) )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_4_2 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_4_3 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH14 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH14 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_4_4 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) >= ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) >= ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= (j + 1 )) ”
  &&  “ ((j + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_5 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  EX (dist_i: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_i ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_5_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1 ))) X )
.

Definition floyd_adjacency_matrix_2Darray_entail_wit_6 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
|--
  EX (dist_k: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= (k + 1 )) ”
  &&  “ ((k + 1 ) <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1 ))) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_k ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
  **  ((( &( "i" ) )) # Int  |->_)
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_2Darray_entail_wit_6_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1 ))) X )
.

Definition floyd_adjacency_matrix_2Darray_return_wit_1 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
|--
  EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_2Darray_return_wit_1_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (i * (10 * sizeof(INT)))) + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (i * (10 * sizeof(INT)))) k 0 10 (Znth i dist_j inhabitant) )
  **  (IntArray2.missing_i dist i 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH3 : (j < n)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= j)) (PreH12 : (j <= n)) (PreH13 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH14 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (k * (10 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (k * (10 * sizeof(INT)))) j 0 10 (Znth k dist_j inhabitant) )
  **  (IntArray2.missing_i dist k 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_3 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (i * (10 * sizeof(INT)))) + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (i * (10 * sizeof(INT)))) k 0 10 (Znth i dist_j inhabitant) )
  **  (IntArray2.missing_i dist i 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_4 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (k * (10 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (k * (10 * sizeof(INT)))) j 0 10 (Znth k dist_j inhabitant) )
  **  (IntArray2.missing_i dist k 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_5 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (j < n)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= j)) (PreH13 : (j <= n)) (PreH14 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH15 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH16 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (i * (10 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (i * (10 * sizeof(INT)))) j 0 10 (Znth i dist_j inhabitant) )
  **  (IntArray2.missing_i dist i 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_6 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (i * (10 * sizeof(INT)))) + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (i * (10 * sizeof(INT)))) k 0 10 (Znth i dist_j inhabitant) )
  **  (IntArray2.missing_i dist i 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_7 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (k * (10 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)))
  **  (IntArray.missing_i (dist + (k * (10 * sizeof(INT)))) j 0 10 (Znth k dist_j inhabitant) )
  **  (IntArray2.missing_i dist k 0 10 10 dist_j )
.

Definition floyd_adjacency_matrix_2Darray_partial_solve_wit_8 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))) (PreH2 : (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000)) (PreH3 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH5 : (j < n)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= j)) (PreH14 : (j <= n)) (PreH15 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH16 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH17 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH18 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray2.full dist 10 10 dist_j )
|--
  “ ((((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) + ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) ) < ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0))) ”
  &&  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (j < n) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j <= n) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  ((((dist + (i * (10 * sizeof(INT)))) + (j * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i (dist + (i * (10 * sizeof(INT)))) j 0 10 (Znth i dist_j inhabitant) )
  **  (IntArray2.missing_i dist i 0 10 10 dist_j )
.

(* Shallow FunAssertion specs for floyd_adjacency_matrix_2Darray. *)
Definition floyd_adjacency_matrix_2Darray_sig : FuncSig := ([i32;  * i32.[10]], void)%ctype.

Definition floyd_adjacency_matrix_2Darray_low_level_spec : naive_C_Rules.Spec floyd_adjacency_matrix_2Darray_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32;  * i32.[10]], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.

Definition floyd_adjacency_matrix_2Darray_high_level_spec : naive_C_Rules.Spec floyd_adjacency_matrix_2Darray_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
HoareFun ([i32;  * i32.[10]], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.

Definition floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec :=
forall (g: G) (dist0: (@list (@list Z))) (n: Z) (dist: Z) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 ))
|--
EX (g_2: G) (dist0_2: (@list (@list Z))) (X: (unit -> (state -> Prop))) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g_2 n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0_2)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g_2) (n)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g_2)) dist dist0_2 ))
  **
  (  (EX (dist1_2: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1_2)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1_2 ))
  -*
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixFlat.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.
Include array2_Strategy_Correct.
Include int_ptr_array2_Strategy_Correct.
Include graph_matrix_Strategy_Correct.

Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_1 : floyd_adjacency_matrix_2Darray_safety_wit_1.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_2 : floyd_adjacency_matrix_2Darray_safety_wit_2.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_3 : floyd_adjacency_matrix_2Darray_safety_wit_3.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_4 : floyd_adjacency_matrix_2Darray_safety_wit_4.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_5 : floyd_adjacency_matrix_2Darray_safety_wit_5.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_6 : floyd_adjacency_matrix_2Darray_safety_wit_6.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_7 : floyd_adjacency_matrix_2Darray_safety_wit_7.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_8 : floyd_adjacency_matrix_2Darray_safety_wit_8.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_9 : floyd_adjacency_matrix_2Darray_safety_wit_9.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_10 : floyd_adjacency_matrix_2Darray_safety_wit_10.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_11 : floyd_adjacency_matrix_2Darray_safety_wit_11.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_12 : floyd_adjacency_matrix_2Darray_safety_wit_12.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_13 : floyd_adjacency_matrix_2Darray_safety_wit_13.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_14 : floyd_adjacency_matrix_2Darray_safety_wit_14.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_15 : floyd_adjacency_matrix_2Darray_safety_wit_15.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_16 : floyd_adjacency_matrix_2Darray_safety_wit_16.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_17 : floyd_adjacency_matrix_2Darray_safety_wit_17.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_18 : floyd_adjacency_matrix_2Darray_safety_wit_18.
Axiom proof_of_floyd_adjacency_matrix_2Darray_safety_wit_19 : floyd_adjacency_matrix_2Darray_safety_wit_19.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_1 : floyd_adjacency_matrix_2Darray_entail_wit_1.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_2 : floyd_adjacency_matrix_2Darray_entail_wit_2.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_3 : floyd_adjacency_matrix_2Darray_entail_wit_3.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_1 : floyd_adjacency_matrix_2Darray_entail_wit_4_1.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_2 : floyd_adjacency_matrix_2Darray_entail_wit_4_2.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_3 : floyd_adjacency_matrix_2Darray_entail_wit_4_3.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_4_4 : floyd_adjacency_matrix_2Darray_entail_wit_4_4.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_5 : floyd_adjacency_matrix_2Darray_entail_wit_5.
Axiom proof_of_floyd_adjacency_matrix_2Darray_entail_wit_6 : floyd_adjacency_matrix_2Darray_entail_wit_6.
Axiom proof_of_floyd_adjacency_matrix_2Darray_return_wit_1 : floyd_adjacency_matrix_2Darray_return_wit_1.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_1 : floyd_adjacency_matrix_2Darray_partial_solve_wit_1.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_2 : floyd_adjacency_matrix_2Darray_partial_solve_wit_2.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_3 : floyd_adjacency_matrix_2Darray_partial_solve_wit_3.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_4 : floyd_adjacency_matrix_2Darray_partial_solve_wit_4.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_5 : floyd_adjacency_matrix_2Darray_partial_solve_wit_5.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_6 : floyd_adjacency_matrix_2Darray_partial_solve_wit_6.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_7 : floyd_adjacency_matrix_2Darray_partial_solve_wit_7.
Axiom proof_of_floyd_adjacency_matrix_2Darray_partial_solve_wit_8 : floyd_adjacency_matrix_2Darray_partial_solve_wit_8.
Axiom proof_of_floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec : floyd_adjacency_matrix_2Darray_low_level_spec_entail_high_level_spec.

End VC_Correct.
