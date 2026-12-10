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
Module floyd_adjacency_matrix_ptr.
Definition low_level_spec : naive_C_Rules.Spec ([i32;  *  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32;  *  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.
End floyd_adjacency_matrix_ptr.
Module graph_matrix_ptr_row.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * i32; i32],  * i32)%ctype :=
  fun F =>
ALL (rows: (@list (@list Z))),
HoareFun ([ *  * i32; i32],  * i32)%ctype
  (fun '((_ as dist), (_ as index)) =>
  (“ (0 <= index) ”
  &&  “ (index < 10) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist rows )))
  (fun '((_ as dist), (_ as index)) retval =>
  (EX (row_ptr: Z) ,
  “ (retval = row_ptr) ”
  &&  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist index row_ptr rows )))
  F.
End graph_matrix_ptr_row.
End Specs.

Module FnPtrSpec.
Module floyd_adjacency_matrix_ptr.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "floyd_adjacency_matrix_ptr" ) ) Specs.floyd_adjacency_matrix_ptr.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "floyd_adjacency_matrix_ptr" ) ) Specs.floyd_adjacency_matrix_ptr.high_level_spec.
End floyd_adjacency_matrix_ptr.
Module graph_matrix_ptr_row.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "graph_matrix_ptr_row" ) ) Specs.graph_matrix_ptr_row.low_level_spec.
End graph_matrix_ptr_row.
End FnPtrSpec.

(*----- Function floyd_adjacency_matrix_ptr -----*)

Definition floyd_adjacency_matrix_ptr_safety_wit_1 :=
forall (g: G) (dist0: (@list (@list Z))) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z)  (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X )),
  ((( &( "j" ) )) # Int  |->_)
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "k" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
  **  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_3 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_4 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (row_i_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : (0 <= n)) (PreH3 : (n <= 10)) (PreH4 : (0 <= k)) (PreH5 : (k < n)) (PreH6 : (0 <= k)) (PreH7 : (k < 10)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i < 10)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH17 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH18 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH19 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH20 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH22 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> row_i_ptr)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_5 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (row_i_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dik < 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH20 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH21 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> row_i_ptr)
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_6 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (row_i_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> row_i_ptr)
|--
  “ ((dik + dkj ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dik + dkj )) ”
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (row_i_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> row_i_ptr)
|--
  “ ((dik + dkj ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dik + dkj )) ”
).

Definition floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (row_i_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> row_i_ptr)
|--
  “ ((dik + dkj ) <= INT_MAX) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_6_split_goal_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (row_i_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj < 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> row_i_ptr)
|--
  “ ((INT_MIN) <= (dik + dkj )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_7 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj ) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH24 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH26 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> retval)
|--
  “ ((dik + dkj ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dik + dkj )) ”
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj ) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH24 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH26 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> retval)
|--
  “ ((dik + dkj ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (dik + dkj )) ”
).

Definition floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj ) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH24 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH26 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> retval)
|--
  “ ((dik + dkj ) <= INT_MAX) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_7_split_goal_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj ) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH24 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH26 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  ((( &( "dkj" ) )) # Int  |-> dkj)
  **  ((( &( "dik" ) )) # Int  |-> dik)
  **  ((( &( "dij" ) )) # Int  |-> dij)
  **  ((( &( "row_k" ) )) # Ptr  |-> row_k_ptr)
  **  ((( &( "row_i" ) )) # Ptr  |-> retval)
|--
  “ ((INT_MIN) <= (dik + dkj )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_8 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj ) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= k)) (PreH12 : (k < 10)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= i)) (PreH16 : (i < 10)) (PreH17 : (0 <= j)) (PreH18 : (j < n)) (PreH19 : (0 <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH22 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH24 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH25 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH26 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH27 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (j * sizeof(INT)))) # Int  |-> (dik + dkj ))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_9 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj ) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= k)) (PreH12 : (k < 10)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= i)) (PreH16 : (i < 10)) (PreH17 : (0 <= j)) (PreH18 : (j < n)) (PreH19 : (0 <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH22 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH24 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH25 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH26 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH27 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (j * sizeof(INT)))) # Int  |-> (dik + dkj ))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_10 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_11 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_12 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH20 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH21 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_13 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH20 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH21 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_14 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= k)) (PreH10 : (k < 10)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= i)) (PreH14 : (i < 10)) (PreH15 : (0 <= j)) (PreH16 : (j < n)) (PreH17 : (0 <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH20 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ ((j + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (j + 1 )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_15 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= k)) (PreH10 : (k < 10)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= i)) (PreH14 : (i < 10)) (PreH15 : (0 <= j)) (PreH16 : (j < n)) (PreH17 : (0 <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH20 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_16 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_17 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_18 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ ((k + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (k + 1 )) ”
.

Definition floyd_adjacency_matrix_ptr_safety_wit_19 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "k" ) )) # Int  |-> k)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition floyd_adjacency_matrix_ptr_entail_wit_1 :=
(
forall (g: G) (dist0: (@list (@list Z))) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X )),
  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
) \/
(
forall (g: G) (dist0: (@list (@list Z))) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X )),
  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
).

Definition floyd_adjacency_matrix_ptr_entail_wit_2 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (0)) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_2_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (0)) X )
.

Definition floyd_adjacency_matrix_ptr_entail_wit_3 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (0)) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_3_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (0)) X )
.

Definition floyd_adjacency_matrix_ptr_entail_wit_4 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH13 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k row_ptr dist_j )
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth k dist_j_2 inhabitant)))) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k retval dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH13 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  TT && emp 
|--
  “ (j < ((@Zlength Z) ((Znth k dist_j inhabitant)))) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH13 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (j < ((@Zlength Z) ((Znth k dist_j inhabitant))))
.

Definition floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH13 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)
.

Definition floyd_adjacency_matrix_ptr_entail_wit_4_split_goal_3 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (j < n)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= j)) (PreH11 : (j <= n)) (PreH12 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH13 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH15 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)
.

Definition floyd_adjacency_matrix_ptr_entail_wit_5 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (0 <= j)) (PreH20 : (j < ((@Zlength Z) ((Znth k dist_j inhabitant))))) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH22 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray.full row_k_ptr ((@Zlength Z) ((Znth k dist_j inhabitant))) (Znth k dist_j inhabitant) )
  **  (IntPtrArray2.missing_i dist 10 k row_k_ptr dist_j )
  **  (((dist + (k * sizeof(PTR)))) # Ptr  |-> row_k_ptr)
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < ((@Zlength Z) ((Znth i dist_j_2 inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j_2 inhabitant)))) ”
  &&  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) = (Znth j (Znth k dist_j_2 inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (0 <= j)) (PreH20 : (j < ((@Zlength Z) ((Znth k dist_j inhabitant))))) (PreH21 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH22 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (IntArray.full row_k_ptr ((@Zlength Z) ((Znth k dist_j inhabitant))) (Znth k dist_j inhabitant) )
  **  (IntPtrArray2.missing_i dist 10 k row_k_ptr dist_j )
  **  (((dist + (k * sizeof(PTR)))) # Ptr  |-> row_k_ptr)
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < ((@Zlength Z) ((Znth i dist_j_2 inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j_2 inhabitant)))) ”
  &&  “ (((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)) = (Znth j (Znth k dist_j_2 inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_ptr_entail_wit_6 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (retval = row_ptr)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (0 <= k)) (PreH21 : (k < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH22 : (0 <= j)) (PreH23 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH24 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH26 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr k 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j_2 inhabitant)))) ”
  &&  “ (dkj = (Znth j (Znth k dist_j_2 inhabitant) 0)) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) = (Znth k (Znth i dist_j_2 inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (retval = row_ptr)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (0 <= k)) (PreH23 : (k < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH24 : (0 <= j)) (PreH25 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH26 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH27 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH28 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH30 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr k 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j_2 inhabitant)))) ”
  &&  “ (dkj = (Znth j (Znth k dist_j_2 inhabitant) 0)) ”
  &&  “ (((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)) = (Znth k (Znth i dist_j_2 inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_ptr_entail_wit_7 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (retval = row_ptr)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (0 <= j)) (PreH21 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (dkj = (Znth j (Znth k dist_j_2 inhabitant) 0)) ”
  &&  “ (dik = (Znth k (Znth i dist_j_2 inhabitant) 0)) ”
  &&  “ (((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)) = (Znth j (Znth i dist_j_2 inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (retval = row_ptr)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (0 <= j)) (PreH23 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH24 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH25 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH26 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH27 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
|--
  EX (dist_j_2: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j_2 inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j_2 inhabitant))) = 10) ”
  &&  “ (dkj = (Znth j (Znth k dist_j_2 inhabitant) 0)) ”
  &&  “ (dik = (Znth k (Znth i dist_j_2 inhabitant) 0)) ”
  &&  “ (((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)) = (Znth j (Znth i dist_j_2 inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j_2 inhabitant) 0)) /\ ((Znth c (Znth r dist_j_2 inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j_2)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j_2 ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j_2 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_ptr_entail_wit_8_1 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH2 : (retval = row_ptr)) (PreH3 : ((dik + dkj ) < dij)) (PreH4 : (dkj < 1000000000)) (PreH5 : (dik < 1000000000)) (PreH6 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH7 : (0 <= n)) (PreH8 : (n <= 10)) (PreH9 : (0 <= k)) (PreH10 : (k < n)) (PreH11 : (0 <= k)) (PreH12 : (k < 10)) (PreH13 : (0 <= i)) (PreH14 : (i < n)) (PreH15 : (0 <= i)) (PreH16 : (i < 10)) (PreH17 : (0 <= j)) (PreH18 : (j < n)) (PreH19 : (0 <= j)) (PreH20 : (j < 10)) (PreH21 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH22 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH23 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH24 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH25 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH26 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH27 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH29 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (j * sizeof(INT)))) # Int  |-> (dik + dkj ))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) <= INT_MAX)) (PreH2 : ((dik + dkj ) >= INT_MIN)) (PreH3 : (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j )) (PreH4 : (retval = row_ptr)) (PreH5 : ((dik + dkj ) < dij)) (PreH6 : (dkj < 1000000000)) (PreH7 : (dik < 1000000000)) (PreH8 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH9 : (0 <= n)) (PreH10 : (n <= 10)) (PreH11 : (0 <= k)) (PreH12 : (k < n)) (PreH13 : (0 <= k)) (PreH14 : (k < 10)) (PreH15 : (0 <= i)) (PreH16 : (i < n)) (PreH17 : (0 <= i)) (PreH18 : (i < 10)) (PreH19 : (0 <= j)) (PreH20 : (j < n)) (PreH21 : (0 <= j)) (PreH22 : (j < 10)) (PreH23 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH24 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH25 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH26 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH27 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH28 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH29 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH30 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH31 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (((retval + (j * sizeof(INT)))) # Int  |-> (dik + dkj ))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
).

Definition floyd_adjacency_matrix_ptr_entail_wit_8_2 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_8_2_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dkj >= 1000000000)) (PreH2 : (dik < 1000000000)) (PreH3 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH4 : (0 <= n)) (PreH5 : (n <= 10)) (PreH6 : (0 <= k)) (PreH7 : (k < n)) (PreH8 : (0 <= k)) (PreH9 : (k < 10)) (PreH10 : (0 <= i)) (PreH11 : (i < n)) (PreH12 : (0 <= i)) (PreH13 : (i < 10)) (PreH14 : (0 <= j)) (PreH15 : (j < n)) (PreH16 : (0 <= j)) (PreH17 : (j < 10)) (PreH18 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH19 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X )
.

Definition floyd_adjacency_matrix_ptr_entail_wit_8_3 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH20 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH21 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH20 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH21 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_8_3_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : (dik >= 1000000000)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH20 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH21 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X )
.

Definition floyd_adjacency_matrix_ptr_entail_wit_8_4 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= k)) (PreH10 : (k < 10)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= i)) (PreH14 : (i < 10)) (PreH15 : (0 <= j)) (PreH16 : (j < n)) (PreH17 : (0 <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH20 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j_2 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= k)) (PreH10 : (k < 10)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= i)) (PreH14 : (i < 10)) (PreH15 : (0 <= j)) (PreH16 : (j < n)) (PreH17 : (0 <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH20 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_8_4_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) >= dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= k)) (PreH10 : (k < 10)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= i)) (PreH14 : (i < 10)) (PreH15 : (0 <= j)) (PreH16 : (j < n)) (PreH17 : (0 <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH20 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) ((j + 1 ))) X )
.

Definition floyd_adjacency_matrix_ptr_entail_wit_9 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((( &( "j" ) )) # Int  |-> j)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
  **  ((( &( "j" ) )) # Int  |->_)
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_9_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) ((i + 1 ))) X )
.

Definition floyd_adjacency_matrix_ptr_entail_wit_10 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((( &( "i" ) )) # Int  |-> i)
  **  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_i )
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
  **  ((( &( "i" ) )) # Int  |->_)
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1 ))) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_entail_wit_10_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_i: (@list (@list Z))) (k: Z) (i: Z)  `(Inhabited (@list Z)) (PreH1 : (i >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i <= n)) (PreH9 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_i inhabitant) 0)) /\ ((Znth c (Znth r dist_i inhabitant) 0) <= 1000000000)))) (PreH10 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_i_k_from (g) (n) (k) (i)) X )) (PreH11 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_i )) (PreH12 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_i )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_i)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) ((k + 1 ))) X )
.

Definition floyd_adjacency_matrix_ptr_return_wit_1 :=
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_k )
|--
  EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )
) \/
(
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  TT && emp 
|--
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  emp
).

Definition floyd_adjacency_matrix_ptr_return_wit_1_split_goal_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist_k: (@list (@list Z))) (k: Z)  `(Inhabited (@list Z)) (PreH1 : (k >= n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k <= n)) (PreH7 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_k inhabitant) 0)) /\ ((Znth c (Znth r dist_k inhabitant) 0) <= 1000000000)))) (PreH8 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) (FloydAdjacencyMatrix2Darray.floyd_k_from (g) (n) (k)) X )) (PreH9 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_k )) (PreH10 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_k )),
  ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_k)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X )
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_1 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (j < n)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= i)) (PreH8 : (i < n)) (PreH9 : (0 <= j)) (PreH10 : (j <= n)) (PreH11 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH12 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH13 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH14 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (0 <= k) ”
  &&  “ (k < 10) ”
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
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_2 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (row_k_ptr: Z) (k: Z) (i: Z) (j: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : (0 <= n)) (PreH3 : (n <= 10)) (PreH4 : (0 <= k)) (PreH5 : (k < n)) (PreH6 : (0 <= k)) (PreH7 : (k < 10)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i < 10)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH17 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH18 : (0 <= j)) (PreH19 : (j < ((@Zlength Z) ((Znth k dist_j inhabitant))))) (PreH20 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH21 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH22 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH23 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist k row_k_ptr dist_j )
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth k dist_j inhabitant)))) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (((row_k_ptr + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth k dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 k row_k_ptr dist_j )
  **  (IntArray.missing_i row_k_ptr j 0 ((@Zlength Z) ((Znth k dist_j inhabitant))) (Znth k dist_j inhabitant) )
  **  (((dist + (k * sizeof(PTR)))) # Ptr  |-> row_k_ptr)
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_3 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : (0 <= n)) (PreH3 : (n <= 10)) (PreH4 : (0 <= k)) (PreH5 : (k < n)) (PreH6 : (0 <= k)) (PreH7 : (k < 10)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i < 10)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH17 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH18 : (0 <= k)) (PreH19 : (k < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH20 : (0 <= j)) (PreH21 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < ((@Zlength Z) ((Znth i dist_j inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j inhabitant)))) ”
  &&  “ (dkj = (Znth j (Znth k dist_j inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_4 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (0 <= k)) (PreH20 : (k < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH21 : (0 <= j)) (PreH22 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH23 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (retval = row_ptr) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < ((@Zlength Z) ((Znth i dist_j inhabitant)))) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j inhabitant)))) ”
  &&  “ (dkj = (Znth j (Znth k dist_j inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (((retval + (k * sizeof(INT)))) # Int  |-> ((@Znth Z) (k) ((Znth i dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr k 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_5 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z)  `(Inhabited (@list Z)) (PreH1 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH2 : (0 <= n)) (PreH3 : (n <= 10)) (PreH4 : (0 <= k)) (PreH5 : (k < n)) (PreH6 : (0 <= k)) (PreH7 : (k < 10)) (PreH8 : (0 <= i)) (PreH9 : (i < n)) (PreH10 : (0 <= i)) (PreH11 : (i < 10)) (PreH12 : (0 <= j)) (PreH13 : (j < n)) (PreH14 : (0 <= j)) (PreH15 : (j < 10)) (PreH16 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH17 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH18 : (0 <= j)) (PreH19 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH20 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH21 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH22 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH23 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH24 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j inhabitant)))) ”
  &&  “ (dkj = (Znth j (Znth k dist_j inhabitant) 0)) ”
  &&  “ (dik = (Znth k (Znth i dist_j inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_6 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH3 : (0 <= n)) (PreH4 : (n <= 10)) (PreH5 : (0 <= k)) (PreH6 : (k < n)) (PreH7 : (0 <= k)) (PreH8 : (k < 10)) (PreH9 : (0 <= i)) (PreH10 : (i < n)) (PreH11 : (0 <= i)) (PreH12 : (i < 10)) (PreH13 : (0 <= j)) (PreH14 : (j < n)) (PreH15 : (0 <= j)) (PreH16 : (j < 10)) (PreH17 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH18 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH19 : (0 <= j)) (PreH20 : (j < ((@Zlength Z) ((Znth i dist_j inhabitant))))) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH24 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH25 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (retval = row_ptr) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < ((@Zlength Z) ((Znth i dist_j inhabitant)))) ”
  &&  “ (dkj = (Znth j (Znth k dist_j inhabitant) 0)) ”
  &&  “ (dik = (Znth k (Znth i dist_j inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (((retval + (j * sizeof(INT)))) # Int  |-> ((@Znth Z) (j) ((Znth i dist_j inhabitant)) (0)))
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_7 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z)  `(Inhabited (@list Z)) (PreH1 : ((dik + dkj ) < dij)) (PreH2 : (dkj < 1000000000)) (PreH3 : (dik < 1000000000)) (PreH4 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH5 : (0 <= n)) (PreH6 : (n <= 10)) (PreH7 : (0 <= k)) (PreH8 : (k < n)) (PreH9 : (0 <= k)) (PreH10 : (k < 10)) (PreH11 : (0 <= i)) (PreH12 : (i < n)) (PreH13 : (0 <= i)) (PreH14 : (i < 10)) (PreH15 : (0 <= j)) (PreH16 : (j < n)) (PreH17 : (0 <= j)) (PreH18 : (j < 10)) (PreH19 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH20 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH21 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH22 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH23 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH24 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH25 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH26 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
|--
  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ ((dik + dkj ) < dij) ”
  &&  “ (dkj < 1000000000) ”
  &&  “ (dik < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (dkj = (Znth j (Znth k dist_j inhabitant) 0)) ”
  &&  “ (dik = (Znth k (Znth i dist_j inhabitant) 0)) ”
  &&  “ (dij = (Znth j (Znth i dist_j inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist_j )
.

Definition floyd_adjacency_matrix_ptr_partial_solve_wit_8 :=
forall (g: G) (X: (unit -> (state -> Prop))) (n: Z) (dist: Z) (dist_j: (@list (@list Z))) (k: Z) (i: Z) (j: Z) (dkj: Z) (dik: Z) (dij: Z) (retval: Z) (row_ptr: Z)  `(Inhabited (@list Z)) (PreH1 : (retval = row_ptr)) (PreH2 : ((dik + dkj ) < dij)) (PreH3 : (dkj < 1000000000)) (PreH4 : (dik < 1000000000)) (PreH5 : (FloydAdjacencyMatrix2Darray.graph_has_size g n )) (PreH6 : (0 <= n)) (PreH7 : (n <= 10)) (PreH8 : (0 <= k)) (PreH9 : (k < n)) (PreH10 : (0 <= k)) (PreH11 : (k < 10)) (PreH12 : (0 <= i)) (PreH13 : (i < n)) (PreH14 : (0 <= i)) (PreH15 : (i < 10)) (PreH16 : (0 <= j)) (PreH17 : (j < n)) (PreH18 : (0 <= j)) (PreH19 : (j < 10)) (PreH20 : (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10)) (PreH21 : (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10)) (PreH22 : (dkj = (Znth j (Znth k dist_j inhabitant) 0))) (PreH23 : (dik = (Znth k (Znth i dist_j inhabitant) 0))) (PreH24 : (dij = (Znth j (Znth i dist_j inhabitant) 0))) (PreH25 : forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000)))) (PreH26 : ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X )) (PreH27 : (FloydAdjacencyMatrix2Darray.matrix_shape dist_j )) (PreH28 : (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j )),
  (GraphMatrixPtr.row_rep 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist i row_ptr dist_j )
|--
  “ (FloydAdjacencyMatrix2Darray.matrix_rows_model dist_j ) ”
  &&  “ (retval = row_ptr) ”
  &&  “ ((dik + dkj ) < dij) ”
  &&  “ (dkj < 1000000000) ”
  &&  “ (dik < 1000000000) ”
  &&  “ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (0 <= n) ”
  &&  “ (n <= 10) ”
  &&  “ (0 <= k) ”
  &&  “ (k < n) ”
  &&  “ (0 <= k) ”
  &&  “ (k < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i < n) ”
  &&  “ (0 <= i) ”
  &&  “ (i < 10) ”
  &&  “ (0 <= j) ”
  &&  “ (j < n) ”
  &&  “ (0 <= j) ”
  &&  “ (j < 10) ”
  &&  “ (((@Zlength Z) ((Znth i dist_j inhabitant))) = 10) ”
  &&  “ (((@Zlength Z) ((Znth k dist_j inhabitant))) = 10) ”
  &&  “ (dkj = (Znth j (Znth k dist_j inhabitant) 0)) ”
  &&  “ (dik = (Znth k (Znth i dist_j inhabitant) 0)) ”
  &&  “ (dij = (Znth j (Znth i dist_j inhabitant) 0)) ”
  &&  “ forall (r : Z), forall (c : Z), (((((0 <= r) /\ (r < 10)) /\ (0 <= c)) /\ (c < 10)) -> ((0 <= (Znth c (Znth r dist_j inhabitant) 0)) /\ ((Znth c (Znth r dist_j inhabitant) 0) <= 1000000000))) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist_j)) (FloydAdjacencyMatrix2Darray.floyd_j_i_k_from (g) (n) (k) (i) (j)) X ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_shape dist_j ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.matrix_values_safe dist_j ) ”
  &&  (((retval + (j * sizeof(INT)))) # Int  |->_)
  **  (IntPtrArray2.missing_i dist 10 i row_ptr dist_j )
  **  (IntArray.missing_i row_ptr j 0 ((@Zlength Z) ((Znth i dist_j inhabitant))) (Znth i dist_j inhabitant) )
  **  (((dist + (i * sizeof(PTR)))) # Ptr  |-> row_ptr)
.

(* Shallow FunAssertion specs for floyd_adjacency_matrix_ptr. *)
Definition floyd_adjacency_matrix_ptr_sig : FuncSig := ([i32;  *  * i32], void)%ctype.

Definition floyd_adjacency_matrix_ptr_low_level_spec : naive_C_Rules.Spec floyd_adjacency_matrix_ptr_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g) (n)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.

Definition floyd_adjacency_matrix_ptr_high_level_spec : naive_C_Rules.Spec floyd_adjacency_matrix_ptr_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list (@list Z))),
HoareFun ([i32;  *  * i32], void)%ctype
  (fun '((_ as n), (_ as dist)) =>
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 )))
  (fun '((_ as n), (_ as dist)) (_ : unit) =>
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
  F.

Definition floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec :=
forall (g: G) (dist0: (@list (@list Z))) (n: Z) (dist: Z) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g n ) ”
  &&  “ (FloydAdjacencyMatrix2Darray.floyd_init_matrix g dist0 ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g)) dist dist0 ))
|--
EX (g_2: G) (dist0_2: (@list (@list Z))) (X: (unit -> (state -> Prop))) ,
  (“ (FloydAdjacencyMatrix2Darray.graph_has_size g_2 n ) ”
  &&  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist0_2)) (FloydAdjacencyMatrix2Darray.floyd_indexed_program (g_2) (n)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 (FloydAdjacencyMatrix2Darray.graph_matrix_model (g_2)) dist dist0_2 ))
  **
  (  (EX (dist1_2: (@list (@list Z))) ,
  “ ((@safeExec state unit) (FloydAdjacencyMatrix2Darray.state_model (dist1_2)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1_2 ))
  -*
  (EX (dist1: (@list (@list Z))) ,
  “ (FloydAdjacencyMatrix2Darray.floyd_shortest_matrix g dist1 ) ”
  &&  (GraphMatrixPtr.store_graph 10 FloydAdjacencyMatrix2Darray.matrix_rows_model dist dist1 )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.
Include array2_Strategy_Correct.
Include int_ptr_array2_Strategy_Correct.
Include graph_matrix_Strategy_Correct.

Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_1 : floyd_adjacency_matrix_ptr_safety_wit_1.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_2 : floyd_adjacency_matrix_ptr_safety_wit_2.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_3 : floyd_adjacency_matrix_ptr_safety_wit_3.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_4 : floyd_adjacency_matrix_ptr_safety_wit_4.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_5 : floyd_adjacency_matrix_ptr_safety_wit_5.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_6 : floyd_adjacency_matrix_ptr_safety_wit_6.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_7 : floyd_adjacency_matrix_ptr_safety_wit_7.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_8 : floyd_adjacency_matrix_ptr_safety_wit_8.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_9 : floyd_adjacency_matrix_ptr_safety_wit_9.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_10 : floyd_adjacency_matrix_ptr_safety_wit_10.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_11 : floyd_adjacency_matrix_ptr_safety_wit_11.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_12 : floyd_adjacency_matrix_ptr_safety_wit_12.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_13 : floyd_adjacency_matrix_ptr_safety_wit_13.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_14 : floyd_adjacency_matrix_ptr_safety_wit_14.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_15 : floyd_adjacency_matrix_ptr_safety_wit_15.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_16 : floyd_adjacency_matrix_ptr_safety_wit_16.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_17 : floyd_adjacency_matrix_ptr_safety_wit_17.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_18 : floyd_adjacency_matrix_ptr_safety_wit_18.
Axiom proof_of_floyd_adjacency_matrix_ptr_safety_wit_19 : floyd_adjacency_matrix_ptr_safety_wit_19.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_1 : floyd_adjacency_matrix_ptr_entail_wit_1.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_2 : floyd_adjacency_matrix_ptr_entail_wit_2.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_3 : floyd_adjacency_matrix_ptr_entail_wit_3.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_4 : floyd_adjacency_matrix_ptr_entail_wit_4.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_5 : floyd_adjacency_matrix_ptr_entail_wit_5.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_6 : floyd_adjacency_matrix_ptr_entail_wit_6.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_7 : floyd_adjacency_matrix_ptr_entail_wit_7.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_1 : floyd_adjacency_matrix_ptr_entail_wit_8_1.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_2 : floyd_adjacency_matrix_ptr_entail_wit_8_2.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_3 : floyd_adjacency_matrix_ptr_entail_wit_8_3.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_8_4 : floyd_adjacency_matrix_ptr_entail_wit_8_4.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_9 : floyd_adjacency_matrix_ptr_entail_wit_9.
Axiom proof_of_floyd_adjacency_matrix_ptr_entail_wit_10 : floyd_adjacency_matrix_ptr_entail_wit_10.
Axiom proof_of_floyd_adjacency_matrix_ptr_return_wit_1 : floyd_adjacency_matrix_ptr_return_wit_1.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_1 : floyd_adjacency_matrix_ptr_partial_solve_wit_1.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_2 : floyd_adjacency_matrix_ptr_partial_solve_wit_2.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_3 : floyd_adjacency_matrix_ptr_partial_solve_wit_3.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_4 : floyd_adjacency_matrix_ptr_partial_solve_wit_4.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_5 : floyd_adjacency_matrix_ptr_partial_solve_wit_5.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_6 : floyd_adjacency_matrix_ptr_partial_solve_wit_6.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_7 : floyd_adjacency_matrix_ptr_partial_solve_wit_7.
Axiom proof_of_floyd_adjacency_matrix_ptr_partial_solve_wit_8 : floyd_adjacency_matrix_ptr_partial_solve_wit_8.
Axiom proof_of_floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec : floyd_adjacency_matrix_ptr_low_level_spec_entail_high_level_spec.

End VC_Correct.
