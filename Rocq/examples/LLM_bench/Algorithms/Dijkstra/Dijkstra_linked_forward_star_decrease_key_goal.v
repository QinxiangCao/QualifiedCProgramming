From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import Algorithms.Dijkstra.Dijkstra.
From GraphLib Require Import Zweight.
Require Import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_lib.
Import DijkstraGraph.
Import DijkstraLinkedForwardStar.
Import DijkstraDecreaseKey.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module dijkstra_linked_forward_star_decrease_key.
Definition low_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (head_values: (@list Z)),
ALL (to_values: (@list Z)),
ALL (weight_values: (@list Z)),
ALL (next_values: (@list Z)),
ALL (dist0: (@list Z)),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (vector_shape dist0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (visited_out: (Z -> Prop))  (dist_out: (@list Z)) ,
  “ ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_out)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (shortest_path_relaxation_bounded g source 1000000000 ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (dist_out: (@list Z)) ,
  “ (dijkstra_shortest_dist g source dist_out ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist_out )))
  F.
End dijkstra_linked_forward_star_decrease_key.
Module dijkstra_linked_forward_star_init.
Definition default : naive_C_Rules.Spec ([i32; i32;  * i32], void)%ctype :=
  fun F =>
ALL (dist0: (@list Z)),
HoareFun ([i32; i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), (_ as dist))) =>
  (“ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), (_ as dist))) (_ : unit) =>
  (EX (dist1: (@list Z)) ,
  “ (dijkstra_init_dist vertex_count source dist1 ) ”
  &&  (IntArray.full dist 10 dist1 )))
  F.
End dijkstra_linked_forward_star_init.
Module pqdk_pop.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32;  * i32;  * i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32;  * i32;  * i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_out), (_ as key_out))))))) =>
  (“ (1 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )
  **  ((data_out) # Int  |->_)
  **  ((key_out) # Int  |->_)))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_out), (_ as key_out))))))) (_ : unit) =>
  (EX (popped: (Z * Z))  (key_out_v: Z)  (data_out_v: Z) ,
  “ (key_out_v = (item_key (popped))) ”
  &&  “ (data_out_v = (item_data (popped))) ”
  &&  “ (partial_map_minimum M_before popped ) ”
  &&  ((key_out) # Int  |-> key_out_v)
  **  ((data_out) # Int  |-> data_out_v)
  **  ((size) # Int  |-> (n - 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_remove (M_before) ((item_data (popped)))) (n - 1 ) )))
  F.
End pqdk_pop.
Module pqdk_update_or_push.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) =>
  (“ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_update_or_add_pre M_before data_x key_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) (_ : unit) =>
  (EX (n_after: Z) ,
  “ (partial_map_update_or_add_size M_before n n_after data_x key_x ) ”
  &&  ((size) # Int  |-> n_after)
  **  (store_heap key data pos data_bound capacity (partial_map_update_or_add (M_before) (data_x) (key_x)) n_after )))
  F.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) =>
  (“ (0 <= n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_decrease_key_pre M_before data_x key_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) (_ : unit) =>
  (((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity (partial_map_update (M_before) (data_x) (key_x)) n )))
  F.
End pqdk_decrease_key.
Module pqdk_push.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_before: partial_map),
ALL (n: Z),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) =>
  (“ (0 <= n) ”
  &&  “ (n < capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  “ (0 <= data_x) ”
  &&  “ (data_x < data_bound) ”
  &&  “ (partial_map_absent M_before data_x ) ”
  &&  ((size) # Int  |-> n)
  **  (store_heap key data pos data_bound capacity M_before n )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as size), ((_ as data_bound), ((_ as data_x), (_ as key_x))))))) (_ : unit) =>
  (((size) # Int  |-> (n + 1 ))
  **  (store_heap key data pos data_bound capacity (partial_map_add (M_before) (data_x) (key_x)) (n + 1 ) )))
  F.
End pqdk_push.
Module pqdk_sift_down.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_2: partial_map),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) =>
  (“ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  (store_sift_down key data pos data_bound capacity M_2 n idx )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) (_ : unit) =>
  ((store_heap key data pos data_bound capacity M_2 n )))
  F.
End pqdk_sift_down.
Module pqdk_sift_up.
Definition default : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype :=
  fun F =>
ALL (M_2: partial_map),
ALL (capacity: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32; i32], void)%ctype
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) =>
  (“ (0 <= idx) ”
  &&  “ (idx < n) ”
  &&  “ (n <= capacity) ”
  &&  “ (capacity <= heap_capacity) ”
  &&  (store_sift_up key data pos data_bound capacity M_2 n idx )))
  (fun '((_ as key), ((_ as data), ((_ as pos), ((_ as data_bound), ((_ as n), (_ as idx)))))) (_ : unit) =>
  ((store_heap key data pos data_bound capacity M_2 n )))
  F.
End pqdk_sift_up.
End Specs.

Module FnPtrSpec.
Module dijkstra_linked_forward_star_decrease_key.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dijkstra_linked_forward_star_decrease_key" ) ) Specs.dijkstra_linked_forward_star_decrease_key.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dijkstra_linked_forward_star_decrease_key" ) ) Specs.dijkstra_linked_forward_star_decrease_key.high_level_spec.
End dijkstra_linked_forward_star_decrease_key.
Module dijkstra_linked_forward_star_init.
Definition default : Assertion :=
  func_ptr_spec ( &( "dijkstra_linked_forward_star_init" ) ) Specs.dijkstra_linked_forward_star_init.default.
End dijkstra_linked_forward_star_init.
Module pqdk_pop.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_pop" ) ) Specs.pqdk_pop.default.
End pqdk_pop.
Module pqdk_update_or_push.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_update_or_push" ) ) Specs.pqdk_update_or_push.default.
End pqdk_update_or_push.
Module pqdk_decrease_key.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_decrease_key" ) ) Specs.pqdk_decrease_key.default.
End pqdk_decrease_key.
Module pqdk_push.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_push" ) ) Specs.pqdk_push.default.
End pqdk_push.
Module pqdk_sift_down.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_sift_down" ) ) Specs.pqdk_sift_down.default.
End pqdk_sift_down.
Module pqdk_sift_up.
Definition default : Assertion :=
  func_ptr_spec ( &( "pqdk_sift_up" ) ) Specs.pqdk_sift_up.default.
End pqdk_sift_up.
End FnPtrSpec.

(*----- Function dijkstra_linked_forward_star_init -----*)

Definition dijkstra_linked_forward_star_init_safety_wit_1 :=
forall (dist0: (@list Z)) (vertex_count: Z) (source: Z) (dist: Z)  (PreH1 : (0 < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : (0 <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0 )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full dist 10 dist0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_init_safety_wit_2 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (0 < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : (0 <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (0 <= i)) (PreH6 : (i <= 10)) (PreH7 : (dist_init_loop i dist_cur )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dist 10 dist_cur )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition dijkstra_linked_forward_star_init_safety_wit_3 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full dist 10 dist_cur )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition dijkstra_linked_forward_star_init_safety_wit_4 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (IntArray.full dist 10 ((@replace_Znth Z) (i) (1000000000) (dist_cur)) )
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition dijkstra_linked_forward_star_init_safety_wit_5 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (IntArray.full dist 10 ((@replace_Znth Z) (i) (1000000000) (dist_cur)) )
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dijkstra_linked_forward_star_init_safety_wit_6 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full dist 10 dist_cur )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_init_entail_wit_1 :=
(
forall (dist0: (@list Z)) (vertex_count: Z) (source: Z) (dist: Z)  (PreH1 : (0 < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : (0 <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0 )),
  (IntArray.full dist 10 dist0 )
|--
  EX (dist_cur: (@list Z)) ,
  “ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (dist_init_loop 0 dist_cur ) ”
  &&  (IntArray.full dist 10 dist_cur )
) \/
(
forall (dist0: (@list Z)) (vertex_count: Z) (source: Z)  (PreH1 : (0 < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : (0 <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0 )),
  TT && emp 
|--
  “ (dist_init_loop 0 dist0 ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_init_entail_wit_1_split_goal_1 :=
forall (dist0: (@list Z)) (vertex_count: Z) (source: Z)  (PreH1 : (0 < vertex_count)) (PreH2 : (vertex_count <= 10)) (PreH3 : (0 <= source)) (PreH4 : (source < vertex_count)) (PreH5 : (vector_shape dist0 )),
  (dist_init_loop 0 dist0 )
.

Definition dijkstra_linked_forward_star_init_entail_wit_2 :=
(
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (IntArray.full dist 10 ((@replace_Znth Z) (i) (1000000000) (dist_cur)) )
|--
  EX (dist_cur_2: (@list Z)) ,
  “ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 10) ”
  &&  “ (dist_init_loop (i + 1 ) dist_cur_2 ) ”
  &&  (IntArray.full dist 10 dist_cur_2 )
) \/
(
forall (vertex_count: Z) (source: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  TT && emp 
|--
  “ (dist_init_loop (i + 1 ) ((@replace_Znth Z) (i) (1000000000) (dist_cur)) ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_init_entail_wit_2_split_goal_1 :=
forall (vertex_count: Z) (source: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (dist_init_loop (i + 1 ) ((@replace_Znth Z) (i) (1000000000) (dist_cur)) )
.

Definition dijkstra_linked_forward_star_init_return_wit_1 :=
(
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (IntArray.full dist 10 ((@replace_Znth Z) (source) (0) (dist_cur)) )
|--
  EX (dist1: (@list Z)) ,
  “ (dijkstra_init_dist vertex_count source dist1 ) ”
  &&  (IntArray.full dist 10 dist1 )
) \/
(
forall (vertex_count: Z) (source: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  TT && emp 
|--
  “ (dijkstra_init_dist vertex_count source ((@replace_Znth Z) (source) (0) (dist_cur)) ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_init_return_wit_1_split_goal_1 :=
forall (vertex_count: Z) (source: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (dijkstra_init_dist vertex_count source ((@replace_Znth Z) (source) (0) (dist_cur)) )
.

Definition dijkstra_linked_forward_star_init_partial_solve_wit_1 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (IntArray.full dist 10 dist_cur )
|--
  “ (i < 10) ”
  &&  “ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 10) ”
  &&  “ (dist_init_loop i dist_cur ) ”
  &&  (((dist + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist i 0 10 dist_cur )
.

Definition dijkstra_linked_forward_star_init_partial_solve_wit_2 :=
forall (vertex_count: Z) (source: Z) (dist: Z) (dist_cur: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 < vertex_count)) (PreH3 : (vertex_count <= 10)) (PreH4 : (0 <= source)) (PreH5 : (source < vertex_count)) (PreH6 : (0 <= i)) (PreH7 : (i <= 10)) (PreH8 : (dist_init_loop i dist_cur )),
  (IntArray.full dist 10 dist_cur )
|--
  “ (i >= 10) ”
  &&  “ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 10) ”
  &&  “ (dist_init_loop i dist_cur ) ”
  &&  (((dist + (source * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist source 0 10 dist_cur )
.

(*----- Function dijkstra_linked_forward_star_decrease_key -----*)

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist1: (@list Z))  (PreH1 : (dijkstra_init_dist vertex_count source dist1 )) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (0 <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH11 : (vector_shape dist0 )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full ( &( "queue_pos" ) ) 10 )
  **  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
  **  (IntArray.full dist 10 dist1 )
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_2 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (0 <= i)) (PreH2 : (i <= 10)) (PreH3 : (graph_has_size g vertex_count )) (PreH4 : (vertex_valid g source )) (PreH5 : (nonnegative_edges g )) (PreH6 : (0 < heap_capacity)) (PreH7 : (100000 <= heap_capacity)) (PreH8 : ((edge_count + 1 ) <= heap_capacity)) (PreH9 : (dijkstra_init_dist vertex_count source dist_init )) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) i 10 )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_3 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) i 10 )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_4 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) i 10 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_5 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full ( &( "queue_pos" ) ) (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) (i + 1 ) 10 )
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_6 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full ( &( "queue_pos" ) ) (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) (i + 1 ) 10 )
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_7 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "queue_size" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) i 10 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_8 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_9 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_10 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_11 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_12 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_13 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_map: partial_map) (queue_size: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH9 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH10 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_14 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z)  (PreH1 : (queue_size <> 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "cur_distance" ) )) # Int  |->_)
  **  ((( &( "cur_vertex" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_15 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z)  (PreH1 : (queue_size <> 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "cur_distance" ) )) # Int  |->_)
  **  ((( &( "cur_vertex" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_16 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z)  (PreH1 : (queue_size <> 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "cur_distance" ) )) # Int  |->_)
  **  ((( &( "cur_vertex" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_17 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z)  (PreH1 : (queue_size <> 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "cur_distance" ) )) # Int  |->_)
  **  ((( &( "cur_vertex" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_18 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (0 <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : (0 <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_19 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (0 <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : (0 <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH14 : (edge = (-1))) (PreH15 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH16 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_20 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (0 <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : (0 <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH14 : (edge = (-1))) (PreH15 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH16 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_21 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (0 <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : (0 <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH13 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_22 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge <> (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (edge = (-1))) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ False ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_23 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge = (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ False ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_24 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size <= 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (0 <= cur_vertex)) (PreH9 : (cur_vertex < vertex_count)) (PreH10 : (0 <= cur_distance)) (PreH11 : (cur_distance <= 1000000000)) (PreH12 : (0 <= edge)) (PreH13 : (edge < edge_count)) (PreH14 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH15 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH16 : (0 <= neighbor)) (PreH17 : (neighbor < vertex_count)) (PreH18 : (neighbor < 10)) (PreH19 : (0 <= edge_weight)) (PreH20 : (edge_weight <= 1000000000)) (PreH21 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH22 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH23 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH24 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_25 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (edge_weight < 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH23 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH24 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH25 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ False ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_26 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (edge_weight >= 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH23 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH24 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH25 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ ((1000000000 - edge_weight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (1000000000 - edge_weight )) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_27 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (edge_weight >= 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH23 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH24 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH25 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_28 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (cur_distance <= (1000000000 - edge_weight ))) (PreH2 : (edge_weight >= 0)) (PreH3 : (0 <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (0 <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH17 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH18 : (0 <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : (0 <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "candidate" ) )) # Int  |->_)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ ((cur_distance + edge_weight ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (cur_distance + edge_weight )) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_29 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight ))) (PreH23 : (0 <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_30 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight ))) (PreH23 : (0 <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_31 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight ))) (PreH23 : (0 <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dijkstra_linked_forward_star_decrease_key_safety_wit_32 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight ))) (PreH23 : (0 <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  ((( &( "cur_vertex" ) )) # Int  |-> cur_vertex)
  **  ((( &( "cur_distance" ) )) # Int  |-> cur_distance)
  **  ((( &( "edge" ) )) # Int  |-> edge)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge_weight" ) )) # Int  |-> edge_weight)
  **  ((( &( "candidate" ) )) # Int  |-> candidate)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
|--
  “ (10 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 10) ”
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_1 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist1: (@list Z))  (PreH1 : (dijkstra_init_dist vertex_count source dist1 )) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (0 <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH11 : (vector_shape dist0 )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.undef_full ( &( "queue_pos" ) ) 10 )
  **  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
  **  (IntArray.full dist 10 dist1 )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
|--
  EX (dist_init: (@list Z)) ,
  “ (0 <= 0) ”
  &&  “ (0 <= 10) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_init_dist vertex_count source dist_init ) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) 0 ((@repeat_Z Z) ((-1)) (0)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) 0 10 )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (dist1: (@list Z))  (PreH1 : (dijkstra_init_dist vertex_count source dist1 )) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (0 <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH11 : (vector_shape dist0 )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
|--
  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
  &&  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (dist1: (@list Z))  (PreH1 : (dijkstra_init_dist vertex_count source dist1 )) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (0 <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH11 : (vector_shape dist0 )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
|--
  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_1_split_goal_spatial :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (dist1: (@list Z))  (PreH1 : (dijkstra_init_dist vertex_count source dist1 )) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (0 <= edge_count)) (PreH9 : (edge_count <= 100000)) (PreH10 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH11 : (vector_shape dist0 )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
|--
  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_2 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full ( &( "queue_pos" ) ) (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) (i + 1 ) 10 )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
|--
  EX (dist_init_2: (@list Z)) ,
  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= 10) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_init_dist vertex_count source dist_init_2 ) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init_2 )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) (i + 1 ) ((@repeat_Z Z) ((-1)) ((i + 1 ))) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) (i + 1 ) 10 )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 )))) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_2_split_goal_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 ))))
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_3 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) i 10 )
|--
  EX (visited_init: (Z -> Prop))  (dist_init_2: (@list Z))  (queue_map_empty: partial_map)  (queue_map_initial_after: partial_map) ,
  “ (0 = 0) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_init_dist vertex_count source dist_init_2 ) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (visited_set_empty visited_init ) ”
  &&  “ (queue_map_empty = partial_map_empty) ”
  &&  “ (partial_map_absent queue_map_empty source ) ”
  &&  “ (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i >= 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
|--
  EX (visited_init: (Z -> Prop))  (queue_map_initial_after: partial_map) ,
  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_init_dist vertex_count source dist_init ) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (visited_set_empty visited_init ) ”
  &&  “ (partial_map_absent partial_map_empty source ) ”
  &&  “ (dk_map_queue_push_result partial_map_empty queue_map_initial_after source 0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 partial_map_empty 0 )
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_4 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 (partial_map_add (queue_map_empty) (source) (0)) (queue_size + 1 ) )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
|--
  EX (visited_cur: (Z -> Prop))  (dist_cur: (@list Z))  (queue_map: partial_map) ,
  “ (0 <= (queue_size + 1 )) ”
  &&  “ ((queue_size + 1 ) <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map (queue_size + 1 ) )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  TT && emp 
|--
  EX (visited_cur: (Z -> Prop))  (queue_map: partial_map) ,
  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= 100000) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur dist_init (partial_map_add (partial_map_empty) (source) (0)) ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_init (partial_map_add (partial_map_empty) (source) (0)) X ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_5 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z) (popped: (Z * Z)) (key_out_v: Z) (data_out_v: Z)  (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped )) (PreH4 : (queue_size <> 0)) (PreH5 : (0 <= queue_size)) (PreH6 : (queue_size <= 100000)) (PreH7 : (100000 <= heap_capacity)) (PreH8 : ((edge_count + 1 ) <= heap_capacity)) (PreH9 : (graph_has_size g vertex_count )) (PreH10 : (vertex_valid g source )) (PreH11 : (nonnegative_edges g )) (PreH12 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH13 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 (partial_map_remove (queue_map) ((item_data (popped)))) (queue_size - 1 ) )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
|--
  EX (visited_cur_2: (Z -> Prop))  (dist_cur_2: (@list Z))  (queue_map_before: partial_map)  (queue_map_2: partial_map) ,
  “ (0 <= (queue_size - 1 )) ”
  &&  “ ((queue_size - 1 ) < 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur_2 queue_map_before ) ”
  &&  “ (storage_index data_out_v ) ”
  &&  “ (0 <= data_out_v) ”
  &&  “ (data_out_v < vertex_count) ”
  &&  “ (data_out_v < 10) ”
  &&  “ (0 <= key_out_v) ”
  &&  “ (key_out_v <= 1000000000) ”
  &&  “ (dk_map_queue_pop_result queue_map_before queue_map_2 data_out_v key_out_v ) ”
  &&  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur_2 queue_map_2 data_out_v key_out_v X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 (queue_size - 1 ) )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z) (popped: (Z * Z)) (key_out_v: Z) (data_out_v: Z)  (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped )) (PreH4 : (queue_size <> 0)) (PreH5 : (0 <= queue_size)) (PreH6 : (queue_size <= 100000)) (PreH7 : (100000 <= heap_capacity)) (PreH8 : ((edge_count + 1 ) <= heap_capacity)) (PreH9 : (graph_has_size g vertex_count )) (PreH10 : (vertex_valid g source )) (PreH11 : (nonnegative_edges g )) (PreH12 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH13 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  TT && emp 
|--
  EX (visited_cur_2: (Z -> Prop))  (queue_map_before: partial_map)  (queue_map_2: partial_map) ,
  “ (0 <= (queue_size - 1 )) ”
  &&  “ ((queue_size - 1 ) < 100000) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur queue_map_before ) ”
  &&  “ (storage_index (item_data (popped)) ) ”
  &&  “ (0 <= (item_data (popped))) ”
  &&  “ ((item_data (popped)) < vertex_count) ”
  &&  “ ((item_data (popped)) < 10) ”
  &&  “ (0 <= (item_key (popped))) ”
  &&  “ ((item_key (popped)) <= 1000000000) ”
  &&  “ (dk_map_queue_pop_result queue_map_before (partial_map_remove (queue_map) ((item_data (popped)))) (item_data (popped)) (item_key (popped)) ) ”
  &&  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur (partial_map_remove (queue_map) ((item_data (popped)))) (item_data (popped)) (item_key (popped)) X ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_6 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map_before )) (PreH9 : (storage_index cur_vertex )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (cur_vertex < 10)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (dk_map_queue_pop_result queue_map_before queue_map_2 cur_vertex cur_distance )) (PreH16 : (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map_2 cur_vertex cur_distance X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge: (Z -> Prop))  (dist_edge: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values 0) dist_edge queue_map_3 ) ”
  &&  “ ((Znth cur_vertex head_values 0) = (-1)) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values 0) head_values to_values weight_values next_values visited_edge dist_edge queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size ))
  ||
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge: (Z -> Prop))  (dist_edge: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance (Znth cur_vertex head_values 0) dist_edge queue_map_3 ) ”
  &&  “ (0 <= (Znth cur_vertex head_values 0)) ”
  &&  “ ((Znth cur_vertex head_values 0) < edge_count) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth cur_vertex head_values 0) head_values to_values weight_values next_values visited_edge dist_edge queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size ))
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_7 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge <> (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge_2: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ ((Znth edge to_values 0) = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ ((Znth edge weight_values 0) = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= (Znth edge to_values 0)) ”
  &&  “ ((Znth edge to_values 0) < vertex_count) ”
  &&  “ ((Znth edge to_values 0) < 10) ”
  &&  “ (0 <= (Znth edge weight_values 0)) ”
  &&  “ ((Znth edge weight_values 0) <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_edge_2 queue_map_3 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge <> (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  TT && emp 
|--
  EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (queue_map_3: partial_map) ,
  “ ((Znth edge to_values 0) = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ ((Znth edge weight_values 0) = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= (Znth edge to_values 0)) ”
  &&  “ ((Znth edge to_values 0) < vertex_count) ”
  &&  “ ((Znth edge to_values 0) < 10) ”
  &&  “ (0 <= (Znth edge weight_values 0)) ”
  &&  “ ((Znth edge weight_values 0) <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_8 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : ((cur_distance + edge_weight ) < (Znth neighbor dist_edge 0))) (PreH2 : (cur_distance <= (1000000000 - edge_weight ))) (PreH3 : (edge_weight >= 0)) (PreH4 : (0 <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count )) (PreH9 : (vertex_valid g source )) (PreH10 : (nonnegative_edges g )) (PreH11 : (0 <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH18 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : (0 <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full dist 10 ((@replace_Znth Z) (neighbor) ((cur_distance + edge_weight )) (dist_edge)) )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_after: (@list Z))  (queue_map_before: partial_map)  (queue_map_after: partial_map)  (queue_size_after: Z) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size < 100000) ”
  &&  “ (queue_size < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ ((cur_distance + edge_weight ) = (cur_distance + edge_weight )) ”
  &&  “ (0 <= (cur_distance + edge_weight )) ”
  &&  “ ((cur_distance + edge_weight ) <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge dist_after queue_map_before ) ”
  &&  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor (cur_distance + edge_weight ) head_values to_values weight_values next_values visited_edge_2 dist_after queue_map_before X ) ”
  &&  “ (partial_map_update_or_add_pre queue_map_before neighbor (cur_distance + edge_weight ) ) ”
  &&  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor (cur_distance + edge_weight ) ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : ((cur_distance + edge_weight ) < (Znth neighbor dist_edge 0))) (PreH2 : (cur_distance <= (1000000000 - edge_weight ))) (PreH3 : (edge_weight >= 0)) (PreH4 : (0 <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count )) (PreH9 : (vertex_valid g source )) (PreH10 : (nonnegative_edges g )) (PreH11 : (0 <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH18 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : (0 <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  TT && emp 
|--
  EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (queue_map_before: partial_map)  (queue_map_after: partial_map)  (queue_size_after: Z) ,
  “ (queue_size < 100000) ”
  &&  “ (queue_size < heap_capacity) ”
  &&  “ (0 <= (cur_distance + ((@Znth Z) (edge) (weight_values) (0)) )) ”
  &&  “ ((cur_distance + ((@Znth Z) (edge) (weight_values) (0)) ) <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance edge ((@replace_Znth Z) (((@Znth Z) (edge) (to_values) (0))) ((cur_distance + ((@Znth Z) (edge) (weight_values) (0)) )) (dist_edge)) queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge ((@Znth Z) (edge) (to_values) (0)) (cur_distance + ((@Znth Z) (edge) (weight_values) (0)) ) head_values to_values weight_values next_values visited_edge_2 ((@replace_Znth Z) (((@Znth Z) (edge) (to_values) (0))) ((cur_distance + ((@Znth Z) (edge) (weight_values) (0)) )) (dist_edge)) queue_map_2 X ) ”
  &&  “ (partial_map_update_or_add_pre queue_map_2 ((@Znth Z) (edge) (to_values) (0)) (cur_distance + ((@Znth Z) (edge) (weight_values) (0)) ) ) ”
  &&  “ (dk_map_queue_update_or_push_result queue_map_2 queue_map_after queue_size queue_size_after ((@Znth Z) (edge) (to_values) (0)) (cur_distance + ((@Znth Z) (edge) (weight_values) (0)) ) ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z) (n_after: Z)  (PreH1 : (partial_map_update_or_add_size queue_map_before queue_size n_after neighbor candidate )) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size < 100000)) (PreH4 : (queue_size < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (0 <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH17 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH18 : (0 <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : (0 <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (candidate = (cur_distance + edge_weight ))) (PreH24 : (0 <= candidate)) (PreH25 : (candidate <= 1000000000)) (PreH26 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH27 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH28 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH29 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH30 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH31 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full next edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full dist 10 dist_after )
|--
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge: (@list Z))  (queue_map_2: partial_map) ,
  “ (0 <= n_after) ”
  &&  “ (n_after <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values 0) dist_edge queue_map_2 ) ”
  &&  “ ((Znth edge next_values 0) = (-1)) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values 0) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 n_after ))
  ||
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge: (@list Z))  (queue_map_2: partial_map) ,
  “ (0 <= n_after) ”
  &&  “ (n_after <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values 0) dist_edge queue_map_2 ) ”
  &&  “ (0 <= (Znth edge next_values 0)) ”
  &&  “ ((Znth edge next_values 0) < edge_count) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values 0) head_values to_values weight_values next_values visited_edge_2 dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 n_after ))
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : ((cur_distance + edge_weight ) >= (Znth neighbor dist_edge 0))) (PreH2 : (cur_distance <= (1000000000 - edge_weight ))) (PreH3 : (edge_weight >= 0)) (PreH4 : (0 <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count )) (PreH9 : (vertex_valid g source )) (PreH10 : (nonnegative_edges g )) (PreH11 : (0 <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH18 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : (0 <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge_2: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values 0) dist_edge_2 queue_map_3 ) ”
  &&  “ ((Znth edge next_values 0) = (-1)) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values 0) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size ))
  ||
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge_2: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values 0) dist_edge_2 queue_map_3 ) ”
  &&  “ (0 <= (Znth edge next_values 0)) ”
  &&  “ ((Znth edge next_values 0) < edge_count) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values 0) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size ))
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (cur_distance > (1000000000 - edge_weight ))) (PreH2 : (edge_weight >= 0)) (PreH3 : (0 <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (0 <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH17 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH18 : (0 <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : (0 <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full next edge_count next_values )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge_2: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values 0) dist_edge_2 queue_map_3 ) ”
  &&  “ ((Znth edge next_values 0) = (-1)) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values 0) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size ))
  ||
  (EX (visited_cur_2: (Z -> Prop))  (visited_edge_2: (Z -> Prop))  (dist_edge_2: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur_2 cur_vertex visited_edge_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge_2 cur_vertex cur_distance (Znth edge next_values 0) dist_edge_2 queue_map_3 ) ”
  &&  “ (0 <= (Znth edge next_values 0)) ”
  &&  “ ((Znth edge next_values 0) < edge_count) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance (Znth edge next_values 0) head_values to_values weight_values next_values visited_edge_2 dist_edge_2 queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge_2 )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size ))
.

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_10 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge = (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (edge = (-1))) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  EX (visited_cur_2: (Z -> Prop))  (dist_cur: (@list Z))  (queue_map_3: partial_map) ,
  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_cur queue_map_3 ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_cur queue_map_3 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_3 queue_size )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge = (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (edge = (-1))) (PreH16 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  TT && emp 
|--
  EX (visited_cur_2: (Z -> Prop))  (queue_map_3: partial_map) ,
  “ (dijkstra_dk_map_loop_state g source visited_cur_2 dist_edge queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur_2 dist_edge queue_map_2 X ) ”
  &&  emp
).

Definition dijkstra_linked_forward_star_decrease_key_entail_wit_11 :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_map: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  EX (visited_out: (Z -> Prop))  (dist_out: (@list Z))  (queue_map_out: partial_map) ,
  “ (queue_size = 0) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_out dist_out queue_map_out ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_out queue_map_out X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  “ ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_out)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out )
  **  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_pos" ) ) 10 )
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (queue_map_empty: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_map: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  EX (visited_out: (Z -> Prop))  (queue_map_out: partial_map) ,
  “ (queue_size = 0) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_out dist_cur queue_map_out ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_cur queue_map_out X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  “ ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_cur)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.undef_full ( &( "queue_key" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_data" ) ) 100000 )
  **  (IntArray.undef_full ( &( "queue_pos" ) ) 10 )
).

Definition dijkstra_linked_forward_star_decrease_key_return_wit_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_out: (Z -> Prop)) (dist_out: (@list Z)) (queue_map_out: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (dijkstra_dk_map_loop_state g source visited_out dist_out queue_map_out )) (PreH8 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_out dist_out queue_map_out X )) (PreH9 : (forward_star_model g edge_count head_values to_values weight_values next_values )) (PreH10 : ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_out)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out )
|--
  EX (visited_out_2: (Z -> Prop))  (dist_out_2: (@list Z)) ,
  “ ((@safeExec state unit) (graph_state_model (g) (visited_out_2) (dist_out_2)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out_2 )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (graph_has_size g vertex_count )) (PreH2 : (vertex_valid g source )) (PreH3 : (nonnegative_edges g )) (PreH4 : (0 < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (0 <= edge_count)) (PreH8 : (edge_count <= 100000)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (vector_shape dist0 )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (source < vertex_count) ”
  &&  “ (0 <= source) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 < vertex_count) ”
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1 ) <= heap_capacity)) (PreH13 : (0 <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH16 : (vector_shape dist0 )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
).

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1 ) <= heap_capacity)) (PreH13 : (0 <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH16 : (vector_shape dist0 )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (0 < vertex_count) ”
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_2 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1 ) <= heap_capacity)) (PreH13 : (0 <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH16 : (vector_shape dist0 )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (vertex_count <= 10) ”
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_3 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1 ) <= heap_capacity)) (PreH13 : (0 <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH16 : (vector_shape dist0 )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (0 <= source) ”
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure_split_goal_4 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (edge_count <= INT_MAX)) (PreH2 : (source <= INT_MAX)) (PreH3 : (vertex_count <= INT_MAX)) (PreH4 : (edge_count >= INT_MIN)) (PreH5 : (source >= INT_MIN)) (PreH6 : (vertex_count >= INT_MIN)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 < heap_capacity)) (PreH11 : (100000 <= heap_capacity)) (PreH12 : ((edge_count + 1 ) <= heap_capacity)) (PreH13 : (0 <= edge_count)) (PreH14 : (edge_count <= 100000)) (PreH15 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH16 : (vector_shape dist0 )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (source < vertex_count) ”
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_aux :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z)  (PreH1 : (graph_has_size g vertex_count )) (PreH2 : (vertex_valid g source )) (PreH3 : (nonnegative_edges g )) (PreH4 : (0 < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (0 <= edge_count)) (PreH8 : (edge_count <= 100000)) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (vector_shape dist0 )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )
|--
  “ (0 < vertex_count) ”
  &&  “ (vertex_count <= 10) ”
  &&  “ (0 <= source) ”
  &&  “ (source < vertex_count) ”
  &&  “ (vector_shape dist0 ) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (vector_shape dist0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full dist 10 dist0 )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1 := dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure -> dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_aux.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_2 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (dist_init: (@list Z)) (i: Z)  (PreH1 : (i < 10)) (PreH2 : (0 <= i)) (PreH3 : (i <= 10)) (PreH4 : (graph_has_size g vertex_count )) (PreH5 : (vertex_valid g source )) (PreH6 : (nonnegative_edges g )) (PreH7 : (0 < heap_capacity)) (PreH8 : (100000 <= heap_capacity)) (PreH9 : ((edge_count + 1 ) <= heap_capacity)) (PreH10 : (dijkstra_init_dist vertex_count source dist_init )) (PreH11 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH12 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) i 10 )
|--
  “ (i < 10) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= 10) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_init_dist vertex_count source dist_init ) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((( &( "queue_pos" ) ) + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg ( &( "queue_pos" ) ) (i + 1 ) 10 )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (IntArray.undef_seg (( &( "queue_key" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.undef_seg (( &( "queue_data" ) ) + (0 * sizeof(INT))) 0 100000 )
  **  (IntArray.full ( &( "queue_pos" ) ) i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure :=
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (source < 10) ”
  &&  “ (0 <= source) ”
) \/
(
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size <= INT_MAX)) (PreH2 : (edge_count <= INT_MAX)) (PreH3 : (source <= INT_MAX)) (PreH4 : (vertex_count <= INT_MAX)) (PreH5 : (queue_size >= INT_MIN)) (PreH6 : (edge_count >= INT_MIN)) (PreH7 : (source >= INT_MIN)) (PreH8 : (vertex_count >= INT_MIN)) (PreH9 : (queue_size = 0)) (PreH10 : (graph_has_size g vertex_count )) (PreH11 : (vertex_valid g source )) (PreH12 : (nonnegative_edges g )) (PreH13 : (0 < heap_capacity)) (PreH14 : (100000 <= heap_capacity)) (PreH15 : ((edge_count + 1 ) <= heap_capacity)) (PreH16 : (dijkstra_init_dist vertex_count source dist_init )) (PreH17 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH18 : (visited_set_empty visited_init )) (PreH19 : (queue_map_empty = partial_map_empty)) (PreH20 : (partial_map_absent queue_map_empty source )) (PreH21 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH22 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= source) ”
  &&  “ (source < 10) ”
).

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_1 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size <= INT_MAX)) (PreH2 : (edge_count <= INT_MAX)) (PreH3 : (source <= INT_MAX)) (PreH4 : (vertex_count <= INT_MAX)) (PreH5 : (queue_size >= INT_MIN)) (PreH6 : (edge_count >= INT_MIN)) (PreH7 : (source >= INT_MIN)) (PreH8 : (vertex_count >= INT_MIN)) (PreH9 : (queue_size = 0)) (PreH10 : (graph_has_size g vertex_count )) (PreH11 : (vertex_valid g source )) (PreH12 : (nonnegative_edges g )) (PreH13 : (0 < heap_capacity)) (PreH14 : (100000 <= heap_capacity)) (PreH15 : ((edge_count + 1 ) <= heap_capacity)) (PreH16 : (dijkstra_init_dist vertex_count source dist_init )) (PreH17 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH18 : (visited_set_empty visited_init )) (PreH19 : (queue_map_empty = partial_map_empty)) (PreH20 : (partial_map_absent queue_map_empty source )) (PreH21 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH22 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= source) ”
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure_split_goal_2 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size <= INT_MAX)) (PreH2 : (edge_count <= INT_MAX)) (PreH3 : (source <= INT_MAX)) (PreH4 : (vertex_count <= INT_MAX)) (PreH5 : (queue_size >= INT_MIN)) (PreH6 : (edge_count >= INT_MIN)) (PreH7 : (source >= INT_MIN)) (PreH8 : (vertex_count >= INT_MIN)) (PreH9 : (queue_size = 0)) (PreH10 : (graph_has_size g vertex_count )) (PreH11 : (vertex_valid g source )) (PreH12 : (nonnegative_edges g )) (PreH13 : (0 < heap_capacity)) (PreH14 : (100000 <= heap_capacity)) (PreH15 : ((edge_count + 1 ) <= heap_capacity)) (PreH16 : (dijkstra_init_dist vertex_count source dist_init )) (PreH17 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH18 : (visited_set_empty visited_init )) (PreH19 : (queue_map_empty = partial_map_empty)) (PreH20 : (partial_map_absent queue_map_empty source )) (PreH21 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH22 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  ((( &( "vertex_count" ) )) # Int  |-> vertex_count)
  **  ((( &( "source" ) )) # Int  |-> source)
  **  ((( &( "edge_count" ) )) # Int  |-> edge_count)
  **  ((( &( "head" ) )) # Ptr  |-> head)
  **  ((( &( "to" ) )) # Ptr  |-> to)
  **  ((( &( "weight" ) )) # Ptr  |-> weight)
  **  ((( &( "next" ) )) # Ptr  |-> next)
  **  ((( &( "dist" ) )) # Ptr  |-> dist)
  **  ((( &( "queue_size" ) )) # Int  |-> queue_size)
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (source < 10) ”
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_aux :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (visited_init: (Z -> Prop)) (dist_init: (@list Z)) (queue_map_initial_after: partial_map) (queue_size: Z)  (PreH1 : (queue_size = 0)) (PreH2 : (graph_has_size g vertex_count )) (PreH3 : (vertex_valid g source )) (PreH4 : (nonnegative_edges g )) (PreH5 : (0 < heap_capacity)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (dijkstra_init_dist vertex_count source dist_init )) (PreH9 : (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X )) (PreH10 : (visited_set_empty visited_init )) (PreH11 : (queue_map_empty = partial_map_empty)) (PreH12 : (partial_map_absent queue_map_empty source )) (PreH13 : (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 )) (PreH14 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty 0 )
|--
  “ (0 <= queue_size) ”
  &&  “ (queue_size < 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ (0 <= source) ”
  &&  “ (source < 10) ”
  &&  “ (partial_map_absent queue_map_empty source ) ”
  &&  “ (queue_size = 0) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (dijkstra_init_dist vertex_count source dist_init ) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (visited_set_empty visited_init ) ”
  &&  “ (queue_map_empty = partial_map_empty) ”
  &&  “ (partial_map_absent queue_map_empty source ) ”
  &&  “ (dk_map_queue_push_result queue_map_empty queue_map_initial_after source 0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_empty queue_size )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_init )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3 := dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure -> dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_aux.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_4 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_size: Z)  (PreH1 : (queue_size <> 0)) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map )) (PreH10 : (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X )) (PreH11 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
|--
  “ (1 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ (queue_size <> 0) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map ) ”
  &&  “ (dijkstra_dk_map_loop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map queue_size )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_5 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (dist_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (100000 <= heap_capacity)) (PreH4 : ((edge_count + 1 ) <= heap_capacity)) (PreH5 : (graph_has_size g vertex_count )) (PreH6 : (vertex_valid g source )) (PreH7 : (nonnegative_edges g )) (PreH8 : (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map_before )) (PreH9 : (storage_index cur_vertex )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (cur_vertex < 10)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (dk_map_queue_pop_result queue_map_before queue_map_2 cur_vertex cur_distance )) (PreH16 : (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map_2 cur_vertex cur_distance X )) (PreH17 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (0 <= queue_size) ”
  &&  “ (queue_size < 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (dijkstra_dk_map_loop_state g source visited_cur dist_cur queue_map_before ) ”
  &&  “ (storage_index cur_vertex ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (cur_vertex < 10) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (dk_map_queue_pop_result queue_map_before queue_map_2 cur_vertex cur_distance ) ”
  &&  “ (dijkstra_dk_map_after_pop_refines g source head_values to_values weight_values next_values visited_cur dist_cur queue_map_2 cur_vertex cur_distance X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((head + (cur_vertex * sizeof(INT)))) # Int  |-> (Znth cur_vertex head_values 0))
  **  (IntArray.missing_i head cur_vertex 0 vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_cur )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_6 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge <> (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (edge <> (-1)) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((to + (edge * sizeof(INT)))) # Int  |-> (Znth edge to_values 0))
  **  (IntArray.missing_i to edge 0 edge_count to_values )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_7 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z)  (PreH1 : (edge <> (-1))) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size <= 100000)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH14 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH18 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full to edge_count to_values )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (edge <> (-1)) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((weight + (edge * sizeof(INT)))) # Int  |-> (Znth edge weight_values 0))
  **  (IntArray.missing_i weight edge 0 edge_count weight_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_8 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (cur_distance <= (1000000000 - edge_weight ))) (PreH2 : (edge_weight >= 0)) (PreH3 : (0 <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (0 <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH17 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH18 : (0 <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : (0 <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (cur_distance <= (1000000000 - edge_weight )) ”
  &&  “ (edge_weight >= 0) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((dist + (neighbor * sizeof(INT)))) # Int  |-> (Znth neighbor dist_edge 0))
  **  (IntArray.missing_i dist neighbor 0 10 dist_edge )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_9 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : ((cur_distance + edge_weight ) < (Znth neighbor dist_edge 0))) (PreH2 : (cur_distance <= (1000000000 - edge_weight ))) (PreH3 : (edge_weight >= 0)) (PreH4 : (0 <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count )) (PreH9 : (vertex_valid g source )) (PreH10 : (nonnegative_edges g )) (PreH11 : (0 <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH18 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : (0 <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full dist 10 dist_edge )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ ((cur_distance + edge_weight ) < (Znth neighbor dist_edge 0)) ”
  &&  “ (cur_distance <= (1000000000 - edge_weight )) ”
  &&  “ (edge_weight >= 0) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((dist + (neighbor * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i dist neighbor 0 10 dist_edge )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_10 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z)  (PreH1 : (0 <= queue_size)) (PreH2 : (queue_size < 100000)) (PreH3 : (queue_size < heap_capacity)) (PreH4 : (100000 <= heap_capacity)) (PreH5 : ((edge_count + 1 ) <= heap_capacity)) (PreH6 : (graph_has_size g vertex_count )) (PreH7 : (vertex_valid g source )) (PreH8 : (nonnegative_edges g )) (PreH9 : (0 <= cur_vertex)) (PreH10 : (cur_vertex < vertex_count)) (PreH11 : (0 <= cur_distance)) (PreH12 : (cur_distance <= 1000000000)) (PreH13 : (0 <= edge)) (PreH14 : (edge < edge_count)) (PreH15 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH16 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH17 : (0 <= neighbor)) (PreH18 : (neighbor < vertex_count)) (PreH19 : (neighbor < 10)) (PreH20 : (0 <= edge_weight)) (PreH21 : (edge_weight <= 1000000000)) (PreH22 : (candidate = (cur_distance + edge_weight ))) (PreH23 : (0 <= candidate)) (PreH24 : (candidate <= 1000000000)) (PreH25 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH26 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH27 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH28 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH29 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH30 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
|--
  “ (0 <= queue_size) ”
  &&  “ (queue_size < 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < 10) ”
  &&  “ (partial_map_update_or_add_pre queue_map_before neighbor candidate ) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size < 100000) ”
  &&  “ (queue_size < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ (candidate = (cur_distance + edge_weight )) ”
  &&  “ (0 <= candidate) ”
  &&  “ (candidate <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before ) ”
  &&  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X ) ”
  &&  “ (partial_map_update_or_add_pre queue_map_before neighbor candidate ) ”
  &&  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_before queue_size )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_11 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_before: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_after: (@list Z)) (queue_map_after: partial_map) (queue_size_after: Z) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z) (candidate: Z) (n_after: Z)  (PreH1 : (partial_map_update_or_add_size queue_map_before queue_size n_after neighbor candidate )) (PreH2 : (0 <= queue_size)) (PreH3 : (queue_size < 100000)) (PreH4 : (queue_size < heap_capacity)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (0 <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH17 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH18 : (0 <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : (0 <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (candidate = (cur_distance + edge_weight ))) (PreH24 : (0 <= candidate)) (PreH25 : (candidate <= 1000000000)) (PreH26 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH27 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before )) (PreH28 : (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X )) (PreH29 : (partial_map_update_or_add_pre queue_map_before neighbor candidate )) (PreH30 : (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate )) (PreH31 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_after )
|--
  “ (partial_map_update_or_add_size queue_map_before queue_size n_after neighbor candidate ) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size < 100000) ”
  &&  “ (queue_size < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ (candidate = (cur_distance + edge_weight )) ”
  &&  “ (0 <= candidate) ”
  &&  “ (candidate <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_after queue_map_before ) ”
  &&  “ (dijkstra_dk_map_after_relax_refines g source cur_vertex cur_distance edge neighbor candidate head_values to_values weight_values next_values visited_edge dist_after queue_map_before X ) ”
  &&  “ (partial_map_update_or_add_pre queue_map_before neighbor candidate ) ”
  &&  “ (dk_map_queue_update_or_push_result queue_map_before queue_map_after queue_size queue_size_after neighbor candidate ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((next + (edge * sizeof(INT)))) # Int  |-> (Znth edge next_values 0))
  **  (IntArray.missing_i next edge 0 edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 (partial_map_update_or_add (queue_map_before) (neighbor) (candidate)) n_after )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full dist 10 dist_after )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_12 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : ((cur_distance + edge_weight ) >= (Znth neighbor dist_edge 0))) (PreH2 : (cur_distance <= (1000000000 - edge_weight ))) (PreH3 : (edge_weight >= 0)) (PreH4 : (0 <= queue_size)) (PreH5 : (queue_size <= 100000)) (PreH6 : (100000 <= heap_capacity)) (PreH7 : ((edge_count + 1 ) <= heap_capacity)) (PreH8 : (graph_has_size g vertex_count )) (PreH9 : (vertex_valid g source )) (PreH10 : (nonnegative_edges g )) (PreH11 : (0 <= cur_vertex)) (PreH12 : (cur_vertex < vertex_count)) (PreH13 : (0 <= cur_distance)) (PreH14 : (cur_distance <= 1000000000)) (PreH15 : (0 <= edge)) (PreH16 : (edge < edge_count)) (PreH17 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH18 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH19 : (0 <= neighbor)) (PreH20 : (neighbor < vertex_count)) (PreH21 : (neighbor < 10)) (PreH22 : (0 <= edge_weight)) (PreH23 : (edge_weight <= 1000000000)) (PreH24 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH25 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH26 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH27 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full dist 10 dist_edge )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ ((cur_distance + edge_weight ) >= (Znth neighbor dist_edge 0)) ”
  &&  “ (cur_distance <= (1000000000 - edge_weight )) ”
  &&  “ (edge_weight >= 0) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((next + (edge * sizeof(INT)))) # Int  |-> (Znth edge next_values 0))
  **  (IntArray.missing_i next edge 0 edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

Definition dijkstra_linked_forward_star_decrease_key_partial_solve_wit_13 :=
forall (g: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (X: (unit -> (state -> Prop))) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (visited_cur: (Z -> Prop)) (visited_edge: (Z -> Prop)) (dist_edge: (@list Z)) (queue_map_2: partial_map) (queue_size: Z) (cur_vertex: Z) (cur_distance: Z) (edge: Z) (neighbor: Z) (edge_weight: Z)  (PreH1 : (cur_distance > (1000000000 - edge_weight ))) (PreH2 : (edge_weight >= 0)) (PreH3 : (0 <= queue_size)) (PreH4 : (queue_size <= 100000)) (PreH5 : (100000 <= heap_capacity)) (PreH6 : ((edge_count + 1 ) <= heap_capacity)) (PreH7 : (graph_has_size g vertex_count )) (PreH8 : (vertex_valid g source )) (PreH9 : (nonnegative_edges g )) (PreH10 : (0 <= cur_vertex)) (PreH11 : (cur_vertex < vertex_count)) (PreH12 : (0 <= cur_distance)) (PreH13 : (cur_distance <= 1000000000)) (PreH14 : (0 <= edge)) (PreH15 : (edge < edge_count)) (PreH16 : (neighbor = ((@Znth Z) (edge) (to_values) (0)))) (PreH17 : (edge_weight = ((@Znth Z) (edge) (weight_values) (0)))) (PreH18 : (0 <= neighbor)) (PreH19 : (neighbor < vertex_count)) (PreH20 : (neighbor < 10)) (PreH21 : (0 <= edge_weight)) (PreH22 : (edge_weight <= 1000000000)) (PreH23 : (visited_set_add visited_cur cur_vertex visited_edge )) (PreH24 : (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 )) (PreH25 : (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X )) (PreH26 : (forward_star_model g edge_count head_values to_values weight_values next_values )),
  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
|--
  “ (cur_distance > (1000000000 - edge_weight )) ”
  &&  “ (edge_weight >= 0) ”
  &&  “ (0 <= queue_size) ”
  &&  “ (queue_size <= 100000) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 <= cur_vertex) ”
  &&  “ (cur_vertex < vertex_count) ”
  &&  “ (0 <= cur_distance) ”
  &&  “ (cur_distance <= 1000000000) ”
  &&  “ (0 <= edge) ”
  &&  “ (edge < edge_count) ”
  &&  “ (neighbor = ((@Znth Z) (edge) (to_values) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (edge) (weight_values) (0))) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count) ”
  &&  “ (neighbor < 10) ”
  &&  “ (0 <= edge_weight) ”
  &&  “ (edge_weight <= 1000000000) ”
  &&  “ (visited_set_add visited_cur cur_vertex visited_edge ) ”
  &&  “ (dijkstra_dk_map_edge_loop_state g source visited_edge cur_vertex cur_distance edge dist_edge queue_map_2 ) ”
  &&  “ (dijkstra_dk_map_edge_loop_refines g source cur_vertex cur_distance edge head_values to_values weight_values next_values visited_edge dist_edge queue_map_2 X ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (((next + (edge * sizeof(INT)))) # Int  |-> (Znth edge next_values 0))
  **  (IntArray.missing_i next edge 0 edge_count next_values )
  **  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full dist 10 dist_edge )
  **  (store_heap (( &( "queue_key" ) ) + (0 * sizeof(INT))) (( &( "queue_data" ) ) + (0 * sizeof(INT))) (( &( "queue_pos" ) ) + (0 * sizeof(INT))) 10 100000 queue_map_2 queue_size )
.

(* Shallow FunAssertion specs for dijkstra_linked_forward_star_decrease_key. *)
Definition dijkstra_linked_forward_star_decrease_key_sig : FuncSig := ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype.

Definition dijkstra_linked_forward_star_decrease_key_low_level_spec : naive_C_Rules.Spec dijkstra_linked_forward_star_decrease_key_sig :=
  fun F =>
ALL (g: G),
ALL (head_values: (@list Z)),
ALL (to_values: (@list Z)),
ALL (weight_values: (@list Z)),
ALL (next_values: (@list Z)),
ALL (dist0: (@list Z)),
ALL (X: (unit -> (state -> Prop))),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g source head_values to_values weight_values next_values X ) ”
  &&  “ (vector_shape dist0 ) ”
  &&  “ (forward_star_model g edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (visited_out: (Z -> Prop))  (dist_out: (@list Z)) ,
  “ ((@safeExec state unit) (graph_state_model (g) (visited_out) (dist_out)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out )))
  F.

Definition dijkstra_linked_forward_star_decrease_key_high_level_spec : naive_C_Rules.Spec dijkstra_linked_forward_star_decrease_key_sig :=
  fun F =>
ALL (g: G),
ALL (dist0: (@list Z)),
HoareFun ([i32; i32; i32;  * i32;  * i32;  * i32;  * i32;  * i32], void)%ctype
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) =>
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (shortest_path_relaxation_bounded g source 1000000000 ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist0 )))
  (fun '((_ as vertex_count), ((_ as source), ((_ as edge_count), ((_ as head), ((_ as to), ((_ as weight), ((_ as next), (_ as dist)))))))) (_ : unit) =>
  (EX (dist_out: (@list Z)) ,
  “ (dijkstra_shortest_dist g source dist_out ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist_out )))
  F.

Definition dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec :=
forall (g: G) (dist0: (@list Z)) (vertex_count: Z) (source: Z) (edge_count: Z) (head: Z) (to: Z) (weight: Z) (next: Z) (dist: Z) ,
  (“ (graph_has_size g vertex_count ) ”
  &&  “ (vertex_valid g source ) ”
  &&  “ (nonnegative_edges g ) ”
  &&  “ (shortest_path_relaxation_bounded g source 1000000000 ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (vector_shape dist0 ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist0 ))
|--
EX (g_2: G) (head_values: (@list Z)) (to_values: (@list Z)) (weight_values: (@list Z)) (next_values: (@list Z)) (dist0_2: (@list Z)) (X: (unit -> (state -> Prop))) ,
  (“ (graph_has_size g_2 vertex_count ) ”
  &&  “ (vertex_valid g_2 source ) ”
  &&  “ (nonnegative_edges g_2 ) ”
  &&  “ (0 < heap_capacity) ”
  &&  “ (100000 <= heap_capacity) ”
  &&  “ ((edge_count + 1 ) <= heap_capacity) ”
  &&  “ (0 <= edge_count) ”
  &&  “ (edge_count <= 100000) ”
  &&  “ (dijkstra_dk_lfs_initial_refines g_2 source head_values to_values weight_values next_values X ) ”
  &&  “ (vector_shape dist0_2 ) ”
  &&  “ (forward_star_model g_2 edge_count head_values to_values weight_values next_values ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist0_2 ))
  **
  (  (EX (visited_out: (Z -> Prop))  (dist_out_2: (@list Z)) ,
  “ ((@safeExec state unit) (graph_state_model (g_2) (visited_out) (dist_out_2)) ((@Monad.ret ( StateRelMonad.M  state) _ unit) (tt)) X ) ”
  &&  (IntArray.full head vertex_count head_values )
  **  (IntArray.full to edge_count to_values )
  **  (IntArray.full weight edge_count weight_values )
  **  (IntArray.full next edge_count next_values )
  **  (IntArray.full dist 10 dist_out_2 ))
  -*
  (EX (dist_out: (@list Z)) ,
  “ (dijkstra_shortest_dist g source dist_out ) ”
  &&  (GraphForwardStar.store_graph g edge_count head to weight next )
  **  (IntArray.full dist 10 dist_out )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_dijkstra_linked_forward_star_init_safety_wit_1 : dijkstra_linked_forward_star_init_safety_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_init_safety_wit_2 : dijkstra_linked_forward_star_init_safety_wit_2.
Axiom proof_of_dijkstra_linked_forward_star_init_safety_wit_3 : dijkstra_linked_forward_star_init_safety_wit_3.
Axiom proof_of_dijkstra_linked_forward_star_init_safety_wit_4 : dijkstra_linked_forward_star_init_safety_wit_4.
Axiom proof_of_dijkstra_linked_forward_star_init_safety_wit_5 : dijkstra_linked_forward_star_init_safety_wit_5.
Axiom proof_of_dijkstra_linked_forward_star_init_safety_wit_6 : dijkstra_linked_forward_star_init_safety_wit_6.
Axiom proof_of_dijkstra_linked_forward_star_init_entail_wit_1 : dijkstra_linked_forward_star_init_entail_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_init_entail_wit_2 : dijkstra_linked_forward_star_init_entail_wit_2.
Axiom proof_of_dijkstra_linked_forward_star_init_return_wit_1 : dijkstra_linked_forward_star_init_return_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_init_partial_solve_wit_1 : dijkstra_linked_forward_star_init_partial_solve_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_init_partial_solve_wit_2 : dijkstra_linked_forward_star_init_partial_solve_wit_2.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_1 : dijkstra_linked_forward_star_decrease_key_safety_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_2 : dijkstra_linked_forward_star_decrease_key_safety_wit_2.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_3 : dijkstra_linked_forward_star_decrease_key_safety_wit_3.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_4 : dijkstra_linked_forward_star_decrease_key_safety_wit_4.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_5 : dijkstra_linked_forward_star_decrease_key_safety_wit_5.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_6 : dijkstra_linked_forward_star_decrease_key_safety_wit_6.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_7 : dijkstra_linked_forward_star_decrease_key_safety_wit_7.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_8 : dijkstra_linked_forward_star_decrease_key_safety_wit_8.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_9 : dijkstra_linked_forward_star_decrease_key_safety_wit_9.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_10 : dijkstra_linked_forward_star_decrease_key_safety_wit_10.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_11 : dijkstra_linked_forward_star_decrease_key_safety_wit_11.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_12 : dijkstra_linked_forward_star_decrease_key_safety_wit_12.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_13 : dijkstra_linked_forward_star_decrease_key_safety_wit_13.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_14 : dijkstra_linked_forward_star_decrease_key_safety_wit_14.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_15 : dijkstra_linked_forward_star_decrease_key_safety_wit_15.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_16 : dijkstra_linked_forward_star_decrease_key_safety_wit_16.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_17 : dijkstra_linked_forward_star_decrease_key_safety_wit_17.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_18 : dijkstra_linked_forward_star_decrease_key_safety_wit_18.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_19 : dijkstra_linked_forward_star_decrease_key_safety_wit_19.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_20 : dijkstra_linked_forward_star_decrease_key_safety_wit_20.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_21 : dijkstra_linked_forward_star_decrease_key_safety_wit_21.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_22 : dijkstra_linked_forward_star_decrease_key_safety_wit_22.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_23 : dijkstra_linked_forward_star_decrease_key_safety_wit_23.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_24 : dijkstra_linked_forward_star_decrease_key_safety_wit_24.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_25 : dijkstra_linked_forward_star_decrease_key_safety_wit_25.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_26 : dijkstra_linked_forward_star_decrease_key_safety_wit_26.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_27 : dijkstra_linked_forward_star_decrease_key_safety_wit_27.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_28 : dijkstra_linked_forward_star_decrease_key_safety_wit_28.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_29 : dijkstra_linked_forward_star_decrease_key_safety_wit_29.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_30 : dijkstra_linked_forward_star_decrease_key_safety_wit_30.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_31 : dijkstra_linked_forward_star_decrease_key_safety_wit_31.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_safety_wit_32 : dijkstra_linked_forward_star_decrease_key_safety_wit_32.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_2 : dijkstra_linked_forward_star_decrease_key_entail_wit_2.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_3 : dijkstra_linked_forward_star_decrease_key_entail_wit_3.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_4 : dijkstra_linked_forward_star_decrease_key_entail_wit_4.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_5 : dijkstra_linked_forward_star_decrease_key_entail_wit_5.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_6 : dijkstra_linked_forward_star_decrease_key_entail_wit_6.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_7 : dijkstra_linked_forward_star_decrease_key_entail_wit_7.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_8 : dijkstra_linked_forward_star_decrease_key_entail_wit_8.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_1 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_1.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_2 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_2.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_9_3 : dijkstra_linked_forward_star_decrease_key_entail_wit_9_3.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_10 : dijkstra_linked_forward_star_decrease_key_entail_wit_10.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_entail_wit_11 : dijkstra_linked_forward_star_decrease_key_entail_wit_11.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_return_wit_1 : dijkstra_linked_forward_star_decrease_key_return_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1_pure.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_1.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_2 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_2.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3_pure.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_3.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_4 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_4.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_5 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_5.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_6 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_6.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_7 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_7.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_8 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_8.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_9 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_9.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_10 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_10.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_11 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_11.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_12 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_12.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_partial_solve_wit_13 : dijkstra_linked_forward_star_decrease_key_partial_solve_wit_13.
Axiom proof_of_dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec : dijkstra_linked_forward_star_decrease_key_low_level_spec_entail_high_level_spec.

End VC_Correct.
