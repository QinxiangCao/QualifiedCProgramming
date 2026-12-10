From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.
Require Import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib.
From ListLib.Base Require Import Positional.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.

Module Specs.
Module prim_forward_star_heap.
Definition low_level_spec : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )))
  F.
End prim_forward_star_heap.
Module malloc_mst_tree.
Definition default : naive_C_Rules.Spec ([],  * struct "mst_tree")%ctype :=
  fun F =>
HoareFun ([],  * struct "mst_tree")%ctype
  (fun _ =>
  (TT && emp ))
  (fun _ retval =>
  (“ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |->_)
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |->_)
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |->_)))
  F.
End malloc_mst_tree.
Module malloc_int_array.
Definition default : naive_C_Rules.Spec ([i32],  * i32)%ctype :=
  fun F =>
HoareFun ([i32],  * i32)%ctype
  (fun n =>
  (“ (n > 0) ”
  &&  emp))
  (fun n retval =>
  ((IntArray.undef_full retval n )))
  F.
End malloc_int_array.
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
Module prim_forward_star_heap.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_forward_star_heap" ) ) Specs.prim_forward_star_heap.low_level_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "prim_forward_star_heap" ) ) Specs.prim_forward_star_heap.high_level_spec.
End prim_forward_star_heap.
Module malloc_mst_tree.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_mst_tree" ) ) Specs.malloc_mst_tree.default.
End malloc_mst_tree.
Module malloc_int_array.
Definition default : Assertion :=
  func_ptr_spec ( &( "malloc_int_array" ) ) Specs.malloc_int_array.default.
End malloc_int_array.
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

(*----- Function prim_forward_star_heap -----*)

Definition prim_forward_star_heap_safety_wit_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "out_u" ) )) # Ptr  |->_)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_2 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "out_u" ) )) # Ptr  |->_)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_3 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "out_v" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_4 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "out_v" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_5 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "out_wt" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_6 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "out_wt" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_7 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "from_new" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_8 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "from_new" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_9 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "to_new" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_10 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "to_new" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_11 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "weight_new" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_5 (2 * m ) )
  **  ((( &( "to_new" ) )) # Ptr  |-> retval_5)
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_12 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "weight_new" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval_5 (2 * m ) )
  **  ((( &( "to_new" ) )) # Ptr  |-> retval_5)
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_13 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_6 (2 * m ) )
  **  ((( &( "weight_new" ) )) # Ptr  |-> retval_6)
  **  (IntArray.undef_full retval_5 (2 * m ) )
  **  ((( &( "to_new" ) )) # Ptr  |-> retval_5)
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> retval_4)
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval (n - 1 ) )
  **  ((( &( "out_u" ) )) # Ptr  |-> retval)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_14 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.undef_seg from_new (2 * i ) (2 * m ) )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition prim_forward_star_heap_safety_wit_15 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.undef_seg from_new (2 * i ) (2 * m ) )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_16 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition prim_forward_star_heap_safety_wit_17 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_18 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition prim_forward_star_heap_safety_wit_19 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_20 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_21 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition prim_forward_star_heap_safety_wit_22 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_23 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_24 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_25 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition prim_forward_star_heap_safety_wit_26 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_27 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_28 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (((2 * i ) + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * i ) + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_29 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ ((2 * i ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * i )) ”
.

Definition prim_forward_star_heap_safety_wit_30 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_31 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_32 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_33 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_34 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (retval: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "link" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "first" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_35 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (retval: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "link" ) )) # Ptr  |->_)
  **  (IntArray.undef_full retval n )
  **  ((( &( "first" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_36 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_2 (2 * m ) )
  **  ((( &( "link" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval n )
  **  ((( &( "first" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_37 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.seg first 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg first i n )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.undef_full link (2 * m ) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_38 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.seg first 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg first i n )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.undef_full link (2 * m ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_39 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg first 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg first (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.undef_full link (2 * m ) )
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_40 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg first 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg first (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.undef_full link (2 * m ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_41 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.seg first 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg first i n )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.undef_full link (2 * m ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_42 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= (2 * m ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g )) (PreH14 : (PrimEnv g src )) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_43 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= (2 * m ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g )) (PreH14 : (PrimEnv g src )) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH16 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_44 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_45 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_46 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg link 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg link (i + 1 ) (2 * m ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_47 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg link 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg link (i + 1 ) (2 * m ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_48 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_49 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= (2 * m ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g )) (PreH14 : (PrimEnv g src )) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH16 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_50 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i <= (2 * m ))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH13 : (array_graph n m lf lt lw g )) (PreH14 : (PrimEnv g src )) (PreH15 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH16 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_51 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full link (2 * m ) ((@replace_Znth Z) (i) ((Znth u l_first 0)) (l_link)) )
  **  (IntArray.full first n ((@replace_Znth Z) (u) (i) (l_first)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "link" ) )) # Ptr  |-> link)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_52 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full link (2 * m ) ((@replace_Znth Z) (i) ((Znth u l_first 0)) (l_link)) )
  **  (IntArray.full first n ((@replace_Znth Z) (u) (i) (l_first)) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  ((( &( "link" ) )) # Ptr  |-> link)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_53 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "i" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 n )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 n )
  **  ((( &( "lowcost" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval n )
  **  ((( &( "visited" ) )) # Ptr  |-> retval)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_54 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_55 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (1000000000 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1000000000) ”
.

Definition prim_forward_star_heap_safety_wit_56 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_57 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_58 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg edge_parent 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg edge_parent (i + 1 ) n )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
|--
  “ ((i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_59 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg edge_parent 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg edge_parent (i + 1 ) n )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "i" ) )) # Int  |-> i)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_60 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "heap_capacity" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (((2 * m ) + 2 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= ((2 * m ) + 2 )) ”
.

Definition prim_forward_star_heap_safety_wit_61 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "heap_capacity" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_62 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "heap_capacity" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_63 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "heap_capacity" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_64 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "heap_size" ) )) # Int  |->_)
  **  (IntArray.undef_full retval_3 n )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 ((2 * m ) + 2 ) )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> retval)
  **  ((( &( "heap_capacity" ) )) # Int  |-> ((2 * m ) + 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_65 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "pos_i" ) )) # Int  |->_)
  **  ((( &( "heap_size" ) )) # Int  |-> 0)
  **  (IntArray.undef_full retval_3 n )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> retval_3)
  **  (IntArray.undef_full retval_2 ((2 * m ) + 2 ) )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> retval_2)
  **  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> retval)
  **  ((( &( "heap_capacity" ) )) # Int  |-> ((2 * m ) + 2 ))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_66 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "pos_i" ) )) # Int  |-> pos_i)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
  **  (IntArray.undef_seg heap_pos pos_i n )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_67 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "pos_i" ) )) # Int  |-> pos_i)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
  **  (IntArray.undef_seg heap_pos pos_i n )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_68 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg heap_pos 0 (pos_i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (pos_i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg heap_pos (pos_i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "pos_i" ) )) # Int  |-> pos_i)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
|--
  “ ((pos_i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (pos_i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_69 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg heap_pos 0 (pos_i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (pos_i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg heap_pos (pos_i + 1 ) n )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "pos_i" ) )) # Int  |-> pos_i)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_70 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
  **  (IntArray.undef_seg heap_pos pos_i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_71 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
  **  (IntArray.undef_seg heap_pos pos_i n )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_72 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_73 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_74 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "chosen" ) )) # Int  |->_)
  **  ((( &( "heap_size" ) )) # Int  |-> (heap_size + 1 ))
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_add (queue_map_empty) (0) (0)) (heap_size + 1 ) )
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_75 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= chosen)) (PreH10 : (chosen <= n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size <= heap_capacity_2)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH21 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_76 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (minIndex: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= chosen)) (PreH10 : (chosen < n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : (0 <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X )) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min )) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.missing_i first minIndex 0 n l_first )
  **  (((first + (minIndex * sizeof(INT)))) # Int  |-> ((@Znth Z) (minIndex) (l_first) (0)))
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (((visited + (minIndex * sizeof(INT)))) # Int  |-> ((@Znth Z) (minIndex) (l_visited) (0)))
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_77 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (minIndex: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= chosen)) (PreH10 : (chosen < n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : (0 <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X )) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min )) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.missing_i first minIndex 0 n l_first )
  **  (((first + (minIndex * sizeof(INT)))) # Int  |-> ((@Znth Z) (minIndex) (l_first) (0)))
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (((visited + (minIndex * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
|--
  “ ((chosen + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (chosen + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_78 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (minIndex: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= chosen)) (PreH10 : (chosen < n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : (0 <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X )) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min )) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.missing_i first minIndex 0 n l_first )
  **  (((first + (minIndex * sizeof(INT)))) # Int  |-> ((@Znth Z) (minIndex) (l_first) (0)))
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (((visited + (minIndex * sizeof(INT)))) # Int  |-> 1)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_79 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (1 <= chosen)) (PreH10 : (chosen <= n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size <= heap_capacity_2)) (PreH13 : (0 <= selected)) (PreH14 : (selected < n)) (PreH15 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g )) (PreH20 : (PrimEnv g src )) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_80 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (1 <= chosen)) (PreH10 : (chosen <= n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size <= heap_capacity_2)) (PreH13 : (0 <= selected)) (PreH14 : (selected < n)) (PreH15 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g )) (PreH20 : (PrimEnv g src )) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_81 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge <> (-1))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : (0 <= selected)) (PreH15 : (selected < n)) (PreH16 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_82 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= current_edge)) (PreH2 : (current_edge <> (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : (0 <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_83 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= current_edge)) (PreH2 : (current_edge <> (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : (0 <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_84 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge < (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_85 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_to_new 0) < n)) (PreH2 : (0 <= (Znth current_edge l_to_new 0))) (PreH3 : (current_edge < (2 * m ))) (PreH4 : (0 <= current_edge)) (PreH5 : (current_edge <> (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : (0 <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_86 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 > current_edge)) (PreH2 : (current_edge <> (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : (0 <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_87 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 > current_edge)) (PreH2 : (current_edge <> (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : (0 <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_88 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge >= (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_89 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge >= (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_90 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (0 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "out_i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_91 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (chosen >= n)) (PreH2 : (heap_size > 0)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "out_i" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_92 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (0 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "mst_idx" ) )) # Int  |->_)
  **  ((( &( "out_i" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_93 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (chosen >= n)) (PreH2 : (heap_size > 0)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "mst_idx" ) )) # Int  |->_)
  **  ((( &( "out_i" ) )) # Int  |-> 1)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_94 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (out_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1 ))) (PreH13 : (mst_idx = (out_i - 1 ))) (PreH14 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent )) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (prim_state_graph_matches rg s )) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH29 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH30 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <> (INT_MIN)) ”
.

Definition prim_forward_star_heap_safety_wit_95 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (out_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1 ))) (PreH13 : (mst_idx = (out_i - 1 ))) (PreH14 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent )) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (prim_state_graph_matches rg s )) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH29 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH30 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_96 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth out_i l_edge_parent 0) = (-1))) (PreH2 : (out_i < n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1 ))) (PreH14 : (mst_idx = (out_i - 1 ))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent )) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH28 : (prim_state_graph_matches rg s )) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH30 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ False ”
.

Definition prim_forward_star_heap_safety_wit_97 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH2 : (out_i < n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1 ))) (PreH14 : (mst_idx = (out_i - 1 ))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent )) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH28 : (prim_state_graph_matches rg s )) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH30 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition prim_forward_star_heap_safety_wit_98 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 > (Znth out_i l_edge_parent 0))) (PreH2 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH3 : (out_i < n)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= out_i)) (PreH13 : (out_i <= n)) (PreH14 : (mst_idx <= (n - 1 ))) (PreH15 : (mst_idx = (out_i - 1 ))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g )) (PreH20 : (PrimEnv g src )) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH23 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH24 : (growing_subgraph_state g s )) (PreH25 : (visited_matches_state g s l_visited )) (PreH26 : ((state_vertex_count (s)) = n)) (PreH27 : (selected_edges_match_state g src s l_edge_parent )) (PreH28 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH29 : (prim_state_graph_matches rg s )) (PreH30 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH31 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ False ”
.

Definition prim_forward_star_heap_safety_wit_99 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= (Znth out_i l_edge_parent 0))) (PreH2 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH3 : (out_i < n)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= out_i)) (PreH13 : (out_i <= n)) (PreH14 : (mst_idx <= (n - 1 ))) (PreH15 : (mst_idx = (out_i - 1 ))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g )) (PreH20 : (PrimEnv g src )) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH23 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH24 : (growing_subgraph_state g s )) (PreH25 : (visited_matches_state g s l_visited )) (PreH26 : ((state_vertex_count (s)) = n)) (PreH27 : (selected_edges_match_state g src s l_edge_parent )) (PreH28 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH29 : (prim_state_graph_matches rg s )) (PreH30 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH31 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ ((2 * m ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (2 * m )) ”
.

Definition prim_forward_star_heap_safety_wit_100 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= (Znth out_i l_edge_parent 0))) (PreH2 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH3 : (out_i < n)) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= out_i)) (PreH13 : (out_i <= n)) (PreH14 : (mst_idx <= (n - 1 ))) (PreH15 : (mst_idx = (out_i - 1 ))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH19 : (array_graph n m lf lt lw g )) (PreH20 : (PrimEnv g src )) (PreH21 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH22 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH23 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH24 : (growing_subgraph_state g s )) (PreH25 : (visited_matches_state g s l_visited )) (PreH26 : ((state_vertex_count (s)) = n)) (PreH27 : (selected_edges_match_state g src s l_edge_parent )) (PreH28 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH29 : (prim_state_graph_matches rg s )) (PreH30 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH31 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (2 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 2) ”
.

Definition prim_forward_star_heap_safety_wit_101 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth out_i l_edge_parent 0) >= (2 * m ))) (PreH2 : (0 <= (Znth out_i l_edge_parent 0))) (PreH3 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH4 : (out_i < n)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i <= n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH34 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ False ”
.

Definition prim_forward_star_heap_safety_wit_102 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth out_i l_edge_parent 0) < (2 * m ))) (PreH2 : (0 <= (Znth out_i l_edge_parent 0))) (PreH3 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH4 : (out_i < n)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i <= n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH34 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ ((n - 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (n - 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_103 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth out_i l_edge_parent 0) < (2 * m ))) (PreH2 : (0 <= (Znth out_i l_edge_parent 0))) (PreH3 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH4 : (out_i < n)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i <= n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH34 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_104 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (mst_idx >= (n - 1 ))) (PreH2 : ((Znth out_i l_edge_parent 0) < (2 * m ))) (PreH3 : (0 <= (Znth out_i l_edge_parent 0))) (PreH4 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH5 : (out_i < n)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= out_i)) (PreH15 : (out_i <= n)) (PreH16 : (mst_idx <= (n - 1 ))) (PreH17 : (mst_idx = (out_i - 1 ))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH20 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH25 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH26 : (growing_subgraph_state g s )) (PreH27 : (visited_matches_state g s l_visited )) (PreH28 : ((state_vertex_count (s)) = n)) (PreH29 : (selected_edges_match_state g src s l_edge_parent )) (PreH30 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH31 : (prim_state_graph_matches rg s )) (PreH32 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH33 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH34 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH35 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "edge_id" ) )) # Int  |-> (Znth out_i l_edge_parent 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ False ”
.

Definition prim_forward_star_heap_safety_wit_105 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_wt 0 (mst_idx + 1 ) ((@app Z) (l_out_wt) (((@cons Z) ((Znth edge_id l_weight_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  ((( &( "edge_id" ) )) # Int  |-> edge_id)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ ((mst_idx + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (mst_idx + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_106 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_wt 0 (mst_idx + 1 ) ((@app Z) (l_out_wt) (((@cons Z) ((Znth edge_id l_weight_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  ((( &( "edge_id" ) )) # Int  |-> edge_id)
  **  ((( &( "mst_idx" ) )) # Int  |-> mst_idx)
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_safety_wit_107 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_wt 0 (mst_idx + 1 ) ((@app Z) (l_out_wt) (((@cons Z) ((Znth edge_id l_weight_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  ((( &( "mst_idx" ) )) # Int  |-> (mst_idx + 1 ))
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ ((out_i + 1 ) <= INT_MAX) ”
  &&  “ ((INT_MIN) <= (out_i + 1 )) ”
.

Definition prim_forward_star_heap_safety_wit_108 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_wt 0 (mst_idx + 1 ) ((@app Z) (l_out_wt) (((@cons Z) ((Znth edge_id l_weight_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  ((( &( "mst_idx" ) )) # Int  |-> (mst_idx + 1 ))
  **  ((( &( "out_i" ) )) # Int  |-> out_i)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> n)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition prim_forward_star_heap_entail_wit_1 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z) (retval_6: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_6 (2 * m ) )
  **  (IntArray.undef_full retval_5 (2 * m ) )
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  EX (l_from_new_prefix: (@list Z))  (l_to_new_prefix: (@list Z))  (l_weight_new_prefix: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix 0 g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.seg retval_4 0 (2 * 0 ) l_from_new_prefix )
  **  (IntArray.undef_seg retval_4 (2 * 0 ) (2 * m ) )
  **  (IntArray.seg retval_5 0 (2 * 0 ) l_to_new_prefix )
  **  (IntArray.undef_seg retval_5 (2 * 0 ) (2 * m ) )
  **  (IntArray.seg retval_6 0 (2 * 0 ) l_weight_new_prefix )
  **  (IntArray.undef_seg retval_6 (2 * 0 ) (2 * m ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_3 (2 * m ) )
  **  (IntArray.undef_full retval_2 (2 * m ) )
  **  (IntArray.undef_full retval (2 * m ) )
|--
  EX (l_from_new_prefix: (@list Z))  (l_to_new_prefix: (@list Z))  (l_weight_new_prefix: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix 0 g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg retval 0 (2 * 0 ) l_from_new_prefix )
  **  (IntArray.undef_seg retval (2 * 0 ) (2 * m ) )
  **  (IntArray.seg retval_2 0 (2 * 0 ) l_to_new_prefix )
  **  (IntArray.undef_seg retval_2 (2 * 0 ) (2 * m ) )
  **  (IntArray.seg retval_3 0 (2 * 0 ) l_weight_new_prefix )
  **  (IntArray.undef_seg retval_3 (2 * 0 ) (2 * m ) )
).

Definition prim_forward_star_heap_entail_wit_2 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  EX (l_from_new_prefix_2: (@list Z))  (l_to_new_prefix_2: (@list Z))  (l_weight_new_prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix (i + 1 ) g l_from_new_prefix_2 l_to_new_prefix_2 l_weight_new_prefix_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * (i + 1 ) ) l_from_new_prefix_2 )
  **  (IntArray.undef_seg from_new (2 * (i + 1 ) ) (2 * m ) )
  **  (IntArray.seg to_new 0 (2 * (i + 1 ) ) l_to_new_prefix_2 )
  **  (IntArray.undef_seg to_new (2 * (i + 1 ) ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * (i + 1 ) ) l_weight_new_prefix_2 )
  **  (IntArray.undef_seg weight_new (2 * (i + 1 ) ) (2 * m ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
|--
  EX (l_from_new_prefix_2: (@list Z))  (l_to_new_prefix_2: (@list Z))  (l_weight_new_prefix_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix (i + 1 ) g l_from_new_prefix_2 l_to_new_prefix_2 l_weight_new_prefix_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.seg from_new 0 (2 * (i + 1 ) ) l_from_new_prefix_2 )
  **  (IntArray.seg to_new 0 (2 * (i + 1 ) ) l_to_new_prefix_2 )
  **  (IntArray.seg weight_new 0 (2 * (i + 1 ) ) l_weight_new_prefix_2 )
).

Definition prim_forward_star_heap_entail_wit_3 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_2 (2 * m ) )
  **  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
|--
  EX (l_from_new: (@list Z))  (l_to_new: (@list Z))  (l_weight_new: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.seg retval 0 0 ((@repeat_Z Z) ((-1)) (0)) )
  **  (IntArray.undef_seg retval 0 n )
  **  (IntArray.undef_full retval_2 (2 * m ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
|--
  EX (l_from_new: (@list Z))  (l_to_new: (@list Z))  (l_weight_new: (@list Z)) ,
  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
).

Definition prim_forward_star_heap_entail_wit_4 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg first 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg first (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.undef_full link (2 * m ) )
|--
  EX (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new_2)) l_from_new_2 )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new_2)) l_to_new_2 )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new_2)) l_weight_new_2 )
  **  (IntArray.seg first 0 (i + 1 ) ((@repeat_Z Z) ((-1)) ((i + 1 ))) )
  **  (IntArray.undef_seg first (i + 1 ) n )
  **  (IntArray.undef_full link (2 * m ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 )))) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_4_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 ))))
.

Definition prim_forward_star_heap_entail_wit_5 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.seg first 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg first i n )
  **  (IntArray.undef_full link (2 * m ) )
|--
  EX (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.seg link 0 0 ((@repeat_Z Z) ((-1)) (0)) )
  **  (IntArray.undef_seg link 0 (2 * m ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
|--
  EX (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
  &&  “ (((@repeat_Z Z) ((-1)) (i)) = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
).

Definition prim_forward_star_heap_entail_wit_6 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg link 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg link (i + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
|--
  EX (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.seg link 0 (i + 1 ) ((@repeat_Z Z) ((-1)) ((i + 1 ))) )
  **  (IntArray.undef_seg link (i + 1 ) (2 * m ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 )))) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_6_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 ))))
.

Definition prim_forward_star_heap_entail_wit_7 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  EX (l_first: (@list Z))  (l_link: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g 0 l_from_new_2 l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (first_link_matches_inserted_vertex_directed_edges g 0 l_from_new ((@repeat_Z Z) ((-1)) (n)) ((@repeat_Z Z) ((-1)) (i)) ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_7_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (first_link_matches_inserted_vertex_directed_edges g 0 l_from_new ((@repeat_Z Z) ((-1)) (n)) ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_forward_star_heap_entail_wit_8 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * m )) ”
  &&  “ ((Znth i l_from_new 0) = ((@Znth Z) (i) (l_from_new_2) (0))) ”
  &&  “ (0 <= (Znth i l_from_new 0)) ”
  &&  “ ((Znth i l_from_new 0) < n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new_2)) l_from_new_2 )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new_2)) l_to_new_2 )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new_2)) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
|--
  EX (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * m )) ”
  &&  “ ((Znth i l_from_new 0) = ((@Znth Z) (i) (l_from_new_2) (0))) ”
  &&  “ (0 <= (Znth i l_from_new 0)) ”
  &&  “ ((Znth i l_from_new 0) < n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new_2 l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_new ((@Zlength Z) (l_from_new_2)) l_from_new_2 )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new_2)) l_to_new_2 )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new_2)) l_weight_new_2 )
).

Definition prim_forward_star_heap_entail_wit_9 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full link (2 * m ) ((@replace_Znth Z) (i) ((Znth u l_first 0)) (l_link)) )
  **  (IntArray.full first n ((@replace_Znth Z) (u) (i) (l_first)) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g (i + 1 ) l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
|--
  EX (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g (i + 1 ) l_from_new_2 ((@replace_Znth Z) (u) (i) (l_first)) ((@replace_Znth Z) (i) ((Znth u l_first 0)) (l_link)) ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
).

Definition prim_forward_star_heap_entail_wit_10 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_3 n )
  **  (IntArray.undef_full retval_2 n )
  **  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.seg retval_2 0 0 ((@repeat_Z Z) (1000000000) (0)) )
  **  (IntArray.undef_seg retval_2 0 n )
  **  (IntArray.seg retval 0 0 ((@repeat_Z Z) (0) (0)) )
  **  (IntArray.undef_seg retval 0 n )
  **  (IntArray.seg retval_3 0 0 ((@repeat_Z Z) ((-1)) (0)) )
  **  (IntArray.undef_seg retval_3 0 n )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (((@repeat_Z Z) (1000000000) (0)) = (@nil Z)) ”
  &&  “ (((@repeat_Z Z) (0) (0)) = (@nil Z)) ”
  &&  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_10_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )
.

Definition prim_forward_star_heap_entail_wit_10_split_goal_2 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (1000000000) (0)) = (@nil Z))
.

Definition prim_forward_star_heap_entail_wit_10_split_goal_3 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (0) (0)) = (@nil Z))
.

Definition prim_forward_star_heap_entail_wit_10_split_goal_4 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) ((-1)) (0)) = (@nil Z))
.

Definition prim_forward_star_heap_entail_wit_11 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg edge_parent 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg edge_parent (i + 1 ) n )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= (i + 1 )) ”
  &&  “ ((i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@repeat_Z Z) (1000000000) ((i + 1 ))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@repeat_Z Z) (0) ((i + 1 ))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.seg edge_parent 0 (i + 1 ) ((@repeat_Z Z) ((-1)) ((i + 1 ))) )
  **  (IntArray.undef_seg edge_parent (i + 1 ) n )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 )))) ”
  &&  “ (((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((i + 1 )))) ”
  &&  “ (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 )))) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_11_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) ((-1)) (i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((i + 1 ))))
.

Definition prim_forward_star_heap_entail_wit_11_split_goal_2 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) = ((@repeat_Z Z) (1000000000) ((i + 1 ))))
.

Definition prim_forward_star_heap_entail_wit_11_split_goal_3 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) = ((@repeat_Z Z) (0) ((i + 1 ))))
.

Definition prim_forward_star_heap_entail_wit_12 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_3 n )
  **  (IntArray.undef_full retval_2 ((2 * m ) + 2 ) )
  **  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (((2 * m ) + 2 ) = ((2 * m ) + 2 )) ”
  &&  “ (0 = 0) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg retval 0 ((2 * m ) + 2 ) )
  **  (IntArray.undef_seg retval_2 0 ((2 * m ) + 2 ) )
  **  (IntArray.seg retval_3 0 0 ((@repeat_Z Z) ((-1)) (0)) )
  **  (IntArray.undef_seg retval_3 0 n )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@repeat_Z Z) (1000000000) (i)) = ((@repeat_Z Z) (1000000000) (n))) ”
  &&  “ (((@repeat_Z Z) (0) (i)) = ((@repeat_Z Z) (0) (n))) ”
  &&  “ (((@repeat_Z Z) ((-1)) (i)) = ((@repeat_Z Z) ((-1)) (n))) ”
  &&  “ (((@repeat_Z Z) ((-1)) (0)) = (@nil Z)) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_12_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (1000000000) (i)) = ((@repeat_Z Z) (1000000000) (n)))
.

Definition prim_forward_star_heap_entail_wit_12_split_goal_2 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) (0) (i)) = ((@repeat_Z Z) (0) (n)))
.

Definition prim_forward_star_heap_entail_wit_12_split_goal_3 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) ((-1)) (i)) = ((@repeat_Z Z) ((-1)) (n)))
.

Definition prim_forward_star_heap_entail_wit_12_split_goal_4 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@repeat_Z Z) ((-1)) (0)) = (@nil Z))
.

Definition prim_forward_star_heap_entail_wit_13 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg heap_pos 0 (pos_i + 1 ) ((@app Z) (((@repeat_Z Z) ((-1)) (pos_i))) (((@cons Z) ((-1)) ((@nil Z))))) )
  **  (IntArray.undef_seg heap_pos (pos_i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z)) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (heap_size = 0) ”
  &&  “ (0 <= (pos_i + 1 )) ”
  &&  “ ((pos_i + 1 ) <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 (pos_i + 1 ) ((@repeat_Z Z) ((-1)) ((pos_i + 1 ))) )
  **  (IntArray.undef_seg heap_pos (pos_i + 1 ) n )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  “ (((@app Z) (((@repeat_Z Z) ((-1)) (pos_i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((pos_i + 1 )))) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_13_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (((@app Z) (((@repeat_Z Z) ((-1)) (pos_i))) (((@cons Z) ((-1)) ((@nil Z))))) = ((@repeat_Z Z) ((-1)) ((pos_i + 1 ))))
.

Definition prim_forward_star_heap_entail_wit_14 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (queue_map_empty: partial_map)  (queue_map_initial: partial_map) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (heap_size = 0) ”
  &&  “ (queue_map_empty = partial_map_empty) ”
  &&  “ (partial_map_absent queue_map_empty src ) ”
  &&  “ (prim_queue_map_initial queue_map_empty queue_map_initial src 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
|--
  EX (queue_map_initial: partial_map) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (heap_size = 0) ”
  &&  “ (partial_map_absent partial_map_empty src ) ”
  &&  “ (prim_queue_map_initial partial_map_empty queue_map_initial src 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 partial_map_empty heap_size )
).

Definition prim_forward_star_heap_entail_wit_15 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_add (queue_map_empty) (0) (0)) (heap_size + 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost: (@list Z))  (l_visited: (@list Z))  (l_edge_parent: (@list Z))  (queue_map: partial_map)  (s: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (heap_size + 1 )) ”
  &&  “ ((heap_size + 1 ) <= heap_capacity_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ (prim_heap_loop_state g src 0 s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ ((0 < n) -> ((heap_size + 1 ) > 0)) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map (heap_size + 1 ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  TT && emp 
|--
  EX (queue_map: partial_map)  (s: St) ,
  “ (0 <= 0) ”
  &&  “ (0 <= n) ”
  &&  “ (0 <= (0 + 1 )) ”
  &&  “ ((0 + 1 ) <= ((2 * m ) + 2 )) ”
  &&  “ (prim_heap_loop_state g 0 0 s ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) ((@repeat_Z Z) (0) (n)) ((@repeat_Z Z) ((-1)) (n)) (partial_map_add (partial_map_empty) (0) (0)) X ) ”
  &&  “ ((0 < n) -> ((0 + 1 ) > 0)) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_16 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z) (popped: (Z * Z)) (key_out_v: Z) (data_out_v: Z)  (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped )) (PreH4 : (chosen < n)) (PreH5 : (heap_size > 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (0 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH25 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH26 : ((chosen < n) -> (heap_size > 0))),
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_remove (queue_map) ((item_data (popped)))) (heap_size - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before: partial_map)  (queue_map_2: partial_map)  (s_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen < n) ”
  &&  “ (0 <= (heap_size - 1 )) ”
  &&  “ ((heap_size - 1 ) < heap_capacity_2) ”
  &&  “ (0 <= data_out_v) ”
  &&  “ (data_out_v < n) ”
  &&  “ (INT_MIN <= key_out_v) ”
  &&  “ (key_out_v <= INT_MAX) ”
  &&  “ (prim_heap_loop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_before X ) ”
  &&  “ (prim_queue_map_pop queue_map_before queue_map_2 data_out_v key_out_v ) ”
  &&  “ (prim_heap_after_pop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_before queue_map_2 data_out_v key_out_v X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.missing_i first data_out_v 0 n l_first_2 )
  **  (((first + (data_out_v * sizeof(INT)))) # Int  |-> ((@Znth Z) (data_out_v) (l_first_2) (0)))
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.missing_i visited data_out_v 0 n l_visited_2 )
  **  (((visited + (data_out_v * sizeof(INT)))) # Int  |-> ((@Znth Z) (data_out_v) (l_visited_2) (0)))
  **  (IntArray.full edge_parent n l_edge_parent_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 (heap_size - 1 ) )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (first: Z) (visited: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z) (popped: (Z * Z)) (key_out_v: Z) (data_out_v: Z)  (PreH1 : (key_out_v = (item_key (popped)))) (PreH2 : (data_out_v = (item_data (popped)))) (PreH3 : (partial_map_minimum queue_map popped )) (PreH4 : (chosen < n)) (PreH5 : (heap_size > 0)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (0 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH25 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH26 : ((chosen < n) -> (heap_size > 0))),
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_remove (queue_map) ((item_data (popped)))) (heap_size - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full visited n l_visited )
|--
  EX (l_first_2: (@list Z))  (l_visited_2: (@list Z))  (queue_map_before: partial_map)  (queue_map_2: partial_map)  (s_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen < n) ”
  &&  “ (0 <= (heap_size - 1 )) ”
  &&  “ ((heap_size - 1 ) < heap_capacity_2) ”
  &&  “ (0 <= data_out_v) ”
  &&  “ (data_out_v < n) ”
  &&  “ (INT_MIN <= key_out_v) ”
  &&  “ (key_out_v <= INT_MAX) ”
  &&  “ (prim_heap_loop_state g src chosen s_2 l_lowcost l_visited_2 l_edge_parent queue_map_before X ) ”
  &&  “ (prim_queue_map_pop queue_map_before queue_map_2 data_out_v key_out_v ) ”
  &&  “ (prim_heap_after_pop_state g src chosen s_2 l_lowcost l_visited_2 l_edge_parent queue_map_before queue_map_2 data_out_v key_out_v X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first_2 l_link ) ”
  &&  (IntArray.missing_i first data_out_v 0 n l_first_2 )
  **  (((first + (data_out_v * sizeof(INT)))) # Int  |-> ((@Znth Z) (data_out_v) (l_first_2) (0)))
  **  (IntArray.missing_i visited data_out_v 0 n l_visited_2 )
  **  (((visited + (data_out_v * sizeof(INT)))) # Int  |-> ((@Znth Z) (data_out_v) (l_visited_2) (0)))
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 (heap_size - 1 ) )
).

Definition prim_forward_star_heap_entail_wit_17 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (minIndex: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= chosen)) (PreH10 : (chosen < n)) (PreH11 : (0 <= heap_size)) (PreH12 : (heap_size < heap_capacity_2)) (PreH13 : (0 <= minIndex)) (PreH14 : (minIndex < n)) (PreH15 : (INT_MIN <= min)) (PreH16 : (min <= INT_MAX)) (PreH17 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X )) (PreH18 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min )) (PreH19 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  ((( &( "minIndex" ) )) # Int  |-> minIndex)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.missing_i first minIndex 0 n l_first )
  **  (((first + (minIndex * sizeof(INT)))) # Int  |-> ((@Znth Z) (minIndex) (l_first) (0)))
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (((visited + (minIndex * sizeof(INT)))) # Int  |-> 1)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
|--
  EX (selected: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur: (@list Z))  (l_edge_parent_cur: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur: partial_map)  (s_2: St)  (s_after: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= (chosen + 1 )) ”
  &&  “ ((chosen + 1 ) <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src (chosen + 1 ) s_2 s_after l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur ((@Znth Z) (minIndex) (l_first) (0)) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map_before: partial_map) (queue_map_2: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (minIndex: Z) (min: Z) (first: Z) (visited: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (1 <= INT_MAX)) (PreH2 : (((@Znth Z) (minIndex) (l_first) (0)) <= INT_MAX)) (PreH3 : (1 >= INT_MIN)) (PreH4 : (((@Znth Z) (minIndex) (l_first) (0)) >= INT_MIN)) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (0 <= chosen)) (PreH14 : (chosen < n)) (PreH15 : (0 <= heap_size)) (PreH16 : (heap_size < heap_capacity_2)) (PreH17 : (0 <= minIndex)) (PreH18 : (minIndex < n)) (PreH19 : (INT_MIN <= min)) (PreH20 : (min <= INT_MAX)) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before X )) (PreH22 : (prim_queue_map_pop queue_map_before queue_map_2 minIndex min )) (PreH23 : (prim_heap_after_pop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map_before queue_map_2 minIndex min X )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH27 : (array_graph n m lf lt lw g )) (PreH28 : (PrimEnv g src )) (PreH29 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH30 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.missing_i first minIndex 0 n l_first )
  **  (((first + (minIndex * sizeof(INT)))) # Int  |-> ((@Znth Z) (minIndex) (l_first) (0)))
  **  (IntArray.missing_i visited minIndex 0 n l_visited )
  **  (((visited + (minIndex * sizeof(INT)))) # Int  |-> 1)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
|--
  EX (selected: Z)  (l_first_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur: partial_map)  (s_2: St)  (s_after: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= (chosen + 1 )) ”
  &&  “ ((chosen + 1 ) <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src (chosen + 1 ) s_2 s_after l_from_new l_first_2 l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited_2)) l_edge_parent_2 l_lowcost l_edge_parent ((@Znth Z) (minIndex) (l_first) (0)) selected min queue_map_before_2 l_lowcost l_edge_parent queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first_2 l_link ) ”
  &&  (IntArray.full first n l_first_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited_2)) )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
).

Definition prim_forward_star_heap_entail_wit_18 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z) (n_after: Z)  (PreH1 : (partial_map_update_or_add_size queue_map_cur heap_size n_after (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) )) (PreH2 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH3 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH4 : ((Znth current_edge l_to_new 0) < n)) (PreH5 : (0 <= (Znth current_edge l_to_new 0))) (PreH6 : (current_edge < (2 * m ))) (PreH7 : (0 <= current_edge)) (PreH8 : (current_edge <> (-1))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m ) + 2 ) < INT_MAX)) (PreH13 : (((4 * m ) + 6 ) < INT_MAX)) (PreH14 : (((2 * m ) + 2 ) <= 100000)) (PreH15 : (src = 0)) (PreH16 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH17 : (1 <= chosen)) (PreH18 : (chosen <= n)) (PreH19 : (0 <= heap_size)) (PreH20 : (heap_size <= heap_capacity_2)) (PreH21 : (0 <= selected)) (PreH22 : (selected < n)) (PreH23 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH27 : (array_graph n m lf lt lw g )) (PreH28 : (PrimEnv g src )) (PreH29 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH30 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 (partial_map_update_or_add (queue_map_cur) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0))) n_after )
  **  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  EX (current_edge_2: Z)  (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_lowcost_next: (@list Z))  (l_edge_parent_next: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (queue_map_next: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= n_after) ”
  &&  “ (n_after <= heap_capacity_2) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (INT_MIN <= (Znth current_edge l_weight_new 0)) ”
  &&  “ ((Znth current_edge l_weight_new 0) <= INT_MAX) ”
  &&  “ ((Znth current_edge l_weight_new 0) < ((@Znth Z) ((Znth current_edge l_to_new 0)) (l_lowcost_cur_2) (0))) ”
  &&  “ (((@Znth Z) ((Znth current_edge l_to_new 0)) (((@replace_Znth Z) (selected_2) (1) (l_visited_2))) (0)) = 0) ”
  &&  “ (current_edge_2 = ((@Znth Z) (current_edge) (l_link_2) (0))) ”
  &&  “ ((Znth current_edge l_to_new 0) = ((@Znth Z) (current_edge) (l_to_new_2) (0))) ”
  &&  “ ((Znth current_edge l_weight_new 0) = ((@Znth Z) (current_edge) (l_weight_new_2) (0))) ”
  &&  “ (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)))) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_next l_edge_parent_next current_edge_2 selected_2 min queue_map_before_2 l_lowcost_next l_edge_parent_next queue_map_next X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_next )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_next )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next n_after )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (n_after: Z)  (PreH1 : (partial_map_update_or_add_size queue_map_cur heap_size n_after (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) )) (PreH2 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH3 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH4 : ((Znth current_edge l_to_new 0) < n)) (PreH5 : (0 <= (Znth current_edge l_to_new 0))) (PreH6 : (current_edge < (2 * m ))) (PreH7 : (0 <= current_edge)) (PreH8 : (current_edge <> (-1))) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m ) + 2 ) < INT_MAX)) (PreH13 : (((4 * m ) + 6 ) < INT_MAX)) (PreH14 : (((2 * m ) + 2 ) <= 100000)) (PreH15 : (src = 0)) (PreH16 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH17 : (1 <= chosen)) (PreH18 : (chosen <= n)) (PreH19 : (0 <= heap_size)) (PreH20 : (heap_size <= heap_capacity_2)) (PreH21 : (0 <= selected)) (PreH22 : (selected < n)) (PreH23 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH27 : (array_graph n m lf lt lw g )) (PreH28 : (PrimEnv g src )) (PreH29 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH30 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (0 <= n_after) ”
  &&  “ (n_after <= ((2 * m ) + 2 )) ”
  &&  “ (INT_MIN <= (Znth current_edge l_weight_new 0)) ”
  &&  “ ((Znth current_edge l_weight_new 0) <= INT_MAX) ”
  &&  “ ((Znth current_edge l_weight_new 0) < ((@Znth Z) ((Znth current_edge l_to_new 0)) (l_lowcost_cur_2) (0))) ”
  &&  “ (((@Znth Z) ((Znth current_edge l_to_new 0)) (((@replace_Znth Z) (selected) (1) (l_visited))) (0)) = 0) ”
  &&  “ ((Znth current_edge l_to_new 0) = ((@Znth Z) (current_edge) (l_to_new) (0))) ”
  &&  “ ((Znth current_edge l_weight_new 0) = ((@Znth Z) (current_edge) (l_weight_new) (0))) ”
  &&  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) ((@Znth Z) (current_edge) (l_link) (0)) selected min queue_map_before_2 ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) (partial_map_update_or_add (queue_map_cur) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0))) X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_1 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_lowcost_next: (@list Z)) (l_edge_parent_next: (@list Z)) (queue_map_before: partial_map) (queue_map_cur_2: partial_map) (queue_map_next: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (heap_size: Z) (chosen: Z) (cur_edge: Z) (to_node: Z) (edge_weight: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= heap_size)) (PreH10 : (heap_size <= heap_capacity_2)) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= selected)) (PreH14 : (selected < n)) (PreH15 : (0 <= cur_edge)) (PreH16 : (cur_edge < (2 * m ))) (PreH17 : (0 <= to_node)) (PreH18 : (to_node < n)) (PreH19 : (INT_MIN <= edge_weight)) (PreH20 : (edge_weight <= INT_MAX)) (PreH21 : (edge_weight < ((@Znth Z) (to_node) (l_lowcost_cur) (0)))) (PreH22 : (((@Znth Z) (to_node) (((@replace_Znth Z) (selected) (1) (l_visited))) (0)) = 0)) (PreH23 : (current_edge = ((@Znth Z) (cur_edge) (l_link) (0)))) (PreH24 : (to_node = ((@Znth Z) (cur_edge) (l_to_new) (0)))) (PreH25 : (edge_weight = ((@Znth Z) (cur_edge) (l_weight_new) (0)))) (PreH26 : (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)))) (PreH27 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X )) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH31 : (array_graph n m lf lt lw g )) (PreH32 : (PrimEnv g src )) (PreH33 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH34 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_next )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_next )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_3: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur (Znth cur_edge l_link 0) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur queue_map_cur_3 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_3 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_lowcost_next: (@list Z)) (l_edge_parent_next: (@list Z)) (queue_map_before: partial_map) (queue_map_cur_2: partial_map) (queue_map_next: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (heap_size: Z) (chosen: Z) (cur_edge: Z) (to_node: Z) (edge_weight: Z) (min: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= heap_size)) (PreH10 : (heap_size <= heap_capacity_2)) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= selected)) (PreH14 : (selected < n)) (PreH15 : (0 <= cur_edge)) (PreH16 : (cur_edge < (2 * m ))) (PreH17 : (0 <= to_node)) (PreH18 : (to_node < n)) (PreH19 : (INT_MIN <= edge_weight)) (PreH20 : (edge_weight <= INT_MAX)) (PreH21 : (edge_weight < ((@Znth Z) (to_node) (l_lowcost_cur) (0)))) (PreH22 : (((@Znth Z) (to_node) (((@replace_Znth Z) (selected) (1) (l_visited))) (0)) = 0)) (PreH23 : (current_edge = ((@Znth Z) (cur_edge) (l_link) (0)))) (PreH24 : (to_node = ((@Znth Z) (cur_edge) (l_to_new) (0)))) (PreH25 : (edge_weight = ((@Znth Z) (cur_edge) (l_weight_new) (0)))) (PreH26 : (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)))) (PreH27 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X )) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH31 : (array_graph n m lf lt lw g )) (PreH32 : (PrimEnv g src )) (PreH33 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH34 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_3: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_next l_edge_parent_next (Znth cur_edge l_link 0) selected min queue_map_before_2 l_lowcost_next l_edge_parent_next (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)) X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_2 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) <> 0)) (PreH2 : ((Znth current_edge l_to_new 0) < n)) (PreH3 : (0 <= (Znth current_edge l_to_new 0))) (PreH4 : (current_edge < (2 * m ))) (PreH5 : (0 <= current_edge)) (PreH6 : (current_edge <> (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m ) + 2 ) < INT_MAX)) (PreH11 : (((4 * m ) + 6 ) < INT_MAX)) (PreH12 : (((2 * m ) + 2 ) <= 100000)) (PreH13 : (src = 0)) (PreH14 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : (0 <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : (0 <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g )) (PreH26 : (PrimEnv g src )) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link 0) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) <> 0)) (PreH2 : ((Znth current_edge l_to_new 0) < n)) (PreH3 : (0 <= (Znth current_edge l_to_new 0))) (PreH4 : (current_edge < (2 * m ))) (PreH5 : (0 <= current_edge)) (PreH6 : (current_edge <> (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m ) + 2 ) < INT_MAX)) (PreH11 : (((4 * m ) + 6 ) < INT_MAX)) (PreH12 : (((2 * m ) + 2 ) <= 100000)) (PreH13 : (src = 0)) (PreH14 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : (0 <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : (0 <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g )) (PreH26 : (PrimEnv g src )) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link 0) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_3 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 > (Znth current_edge l_to_new 0))) (PreH2 : (current_edge < (2 * m ))) (PreH3 : (0 <= current_edge)) (PreH4 : (current_edge <> (-1))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= chosen)) (PreH14 : (chosen <= n)) (PreH15 : (0 <= heap_size)) (PreH16 : (heap_size <= heap_capacity_2)) (PreH17 : (0 <= selected)) (PreH18 : (selected < n)) (PreH19 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link 0) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : (0 > (Znth current_edge l_to_new 0))) (PreH2 : (current_edge < (2 * m ))) (PreH3 : (0 <= current_edge)) (PreH4 : (current_edge <> (-1))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= chosen)) (PreH14 : (chosen <= n)) (PreH15 : (0 <= heap_size)) (PreH16 : (heap_size <= heap_capacity_2)) (PreH17 : (0 <= selected)) (PreH18 : (selected < n)) (PreH19 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link 0) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_4 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_to_new 0) >= n)) (PreH2 : (0 <= (Znth current_edge l_to_new 0))) (PreH3 : (current_edge < (2 * m ))) (PreH4 : (0 <= current_edge)) (PreH5 : (current_edge <> (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : (0 <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link 0) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : ((Znth current_edge l_to_new 0) >= n)) (PreH2 : (0 <= (Znth current_edge l_to_new 0))) (PreH3 : (current_edge < (2 * m ))) (PreH4 : (0 <= current_edge)) (PreH5 : (current_edge <> (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : (0 <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link 0) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_5 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) >= (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (Znth current_edge l_link 0) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) >= (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (Znth current_edge l_link 0) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_6 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 > current_edge)) (PreH2 : (current_edge <> (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : (0 <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (-1) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : (0 > current_edge)) (PreH2 : (current_edge <> (-1))) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : (0 <= selected)) (PreH16 : (selected < n)) (PreH17 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (-1) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_19_7 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge >= (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (selected_2: Z)  (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_lowcost_cur_2: (@list Z))  (l_edge_parent_cur_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected_2) ”
  &&  “ (selected_2 < n) ”
  &&  “ (prim_heap_scan_state g src chosen s_2 s_after_2 l_from_new_2 l_first_2 l_link_2 l_to_new_2 l_weight_new_2 l_lowcost_2 ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) l_edge_parent_2 l_lowcost_cur_2 l_edge_parent_cur_2 (-1) selected_2 min queue_map_before_2 l_lowcost_cur_2 l_edge_parent_cur_2 queue_map_cur_2 X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_cur_2 )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected_2) (1) (l_visited_2)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : (current_edge >= (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (l_lowcost_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_before_2: partial_map)  (queue_map_cur_2: partial_map)  (s_2: St)  (s_after_2: St) ,
  “ (prim_heap_scan_state g 0 chosen s_2 s_after_2 l_from_new l_first l_link l_to_new l_weight_new l_lowcost_2 ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_2 l_lowcost_cur l_edge_parent_cur (-1) selected min queue_map_before_2 l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_20 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge = (-1))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : (0 <= selected)) (PreH15 : (selected < n)) (PreH16 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (queue_map_2: partial_map)  (s_2: St) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ (prim_heap_loop_state g src chosen s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X ) ”
  &&  “ ((chosen < n) -> (heap_size > 0)) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full edge_parent n l_edge_parent_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z)  (PreH1 : (current_edge = (-1))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : (0 <= selected)) (PreH15 : (selected < n)) (PreH16 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH18 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  TT && emp 
|--
  EX (queue_map_2: partial_map)  (s_2: St) ,
  “ (0 <= chosen) ”
  &&  “ (prim_heap_loop_state g 0 chosen s_2 l_lowcost_cur ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent_cur queue_map_cur X ) ”
  &&  “ ((chosen < n) -> (heap_size > 0)) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_21_1 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (0 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_out_u: (@list Z))  (l_out_v: (@list Z))  (l_out_wt: (@list Z))  (queue_map_2: partial_map)  (s_2: St)  (rg: G) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 = (1 - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s_2 ) ”
  &&  “ (prim_result_graph_matches_array_prefix n 0 l_out_u l_out_v l_out_wt g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent_2) (0))) /\ (((@Znth Z) (v) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ ((1 < n) -> ((0 <= ((@Znth Z) (1) (l_edge_parent_2) (0))) /\ (((@Znth Z) (1) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  ((( &( "chosen" ) )) # Int  |-> n)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 0 l_out_u )
  **  (IntArray.undef_seg out_u 0 (n - 1 ) )
  **  (IntArray.seg out_v 0 0 l_out_v )
  **  (IntArray.undef_seg out_v 0 (n - 1 ) )
  **  (IntArray.seg out_wt 0 0 l_out_wt )
  **  (IntArray.undef_seg out_wt 0 (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full edge_parent n l_edge_parent_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z)  (PreH1 : (heap_size <= 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (0 <= chosen)) (PreH11 : (chosen <= n)) (PreH12 : (0 <= heap_size)) (PreH13 : (heap_size <= heap_capacity_2)) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : ((chosen < n) -> (heap_size > 0))),
  TT && emp 
|--
  EX (queue_map_2: partial_map)  (s_2: St)  (rg: G) ,
  “ (chosen = n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 = (1 - 1 )) ”
  &&  “ (prim_heap_done_state g 0 s_2 l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g 0 s_2 l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s_2 ) ”
  &&  “ (prim_result_graph_matches_array_prefix n 0 (@nil Z) (@nil Z) (@nil Z) g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((1 < n) -> ((0 <= ((@Znth Z) (1) (l_edge_parent) (0))) /\ (((@Znth Z) (1) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_21_2 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (chosen >= n)) (PreH2 : (heap_size > 0)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_out_u: (@list Z))  (l_out_v: (@list Z))  (l_out_wt: (@list Z))  (queue_map_2: partial_map)  (s_2: St)  (rg: G) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 = (1 - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s_2 ) ”
  &&  “ (prim_result_graph_matches_array_prefix n 0 l_out_u l_out_v l_out_wt g rg l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent_2) (0))) /\ (((@Znth Z) (v) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ ((1 < n) -> ((0 <= ((@Znth Z) (1) (l_edge_parent_2) (0))) /\ (((@Znth Z) (1) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  ((( &( "chosen" ) )) # Int  |-> n)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 0 l_out_u )
  **  (IntArray.undef_seg out_u 0 (n - 1 ) )
  **  (IntArray.seg out_v 0 0 l_out_v )
  **  (IntArray.undef_seg out_v 0 (n - 1 ) )
  **  (IntArray.seg out_wt 0 0 l_out_wt )
  **  (IntArray.undef_seg out_wt 0 (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full edge_parent n l_edge_parent_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (queue_map: partial_map) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z)  (PreH1 : (chosen >= n)) (PreH2 : (heap_size > 0)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : ((chosen < n) -> (heap_size > 0))),
  TT && emp 
|--
  EX (queue_map_2: partial_map)  (s_2: St)  (rg: G) ,
  “ (chosen = n) ”
  &&  “ (1 <= 1) ”
  &&  “ (1 <= n) ”
  &&  “ (0 <= (n - 1 )) ”
  &&  “ (0 = (1 - 1 )) ”
  &&  “ (prim_heap_done_state g 0 s_2 l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g 0 s_2 l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s_2 ) ”
  &&  “ (prim_result_graph_matches_array_prefix n 0 (@nil Z) (@nil Z) (@nil Z) g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((1 < n) -> ((0 <= ((@Znth Z) (1) (l_edge_parent) (0))) /\ (((@Znth Z) (1) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_22 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (mst_idx < (n - 1 ))) (PreH2 : ((Znth out_i l_edge_parent 0) < (2 * m ))) (PreH3 : (0 <= (Znth out_i l_edge_parent 0))) (PreH4 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH5 : (out_i < n)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= out_i)) (PreH15 : (out_i <= n)) (PreH16 : (mst_idx <= (n - 1 ))) (PreH17 : (mst_idx = (out_i - 1 ))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH20 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH25 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH26 : (growing_subgraph_state g s )) (PreH27 : (visited_matches_state g s l_visited )) (PreH28 : ((state_vertex_count (s)) = n)) (PreH29 : (selected_edges_match_state g src s l_edge_parent )) (PreH30 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH31 : (prim_state_graph_matches rg s )) (PreH32 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH33 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH34 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH35 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_wt_2: (@list Z))  (queue_map_2: partial_map)  (s_2: St)  (rg_2: G) ,
  “ (0 <= (Znth out_i l_edge_parent 0)) ”
  &&  “ ((Znth out_i l_edge_parent 0) < (2 * m )) ”
  &&  “ (mst_idx < (n - 1 )) ”
  &&  “ ((Znth out_i l_edge_parent 0) = ((@Znth Z) (out_i) (l_edge_parent_2) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i < n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg_2 s_2 ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u_2 l_out_v_2 l_out_wt_2 g rg_2 l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent_2) (0))) /\ (((@Znth Z) (v) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u_2 )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  (IntArray.seg out_v 0 mst_idx l_out_v_2 )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt_2 )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.missing_i from_new (Znth out_i l_edge_parent 0) 0 (2 * m ) l_from_new_2 )
  **  (((from_new + ((Znth out_i l_edge_parent 0) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((Znth out_i l_edge_parent 0)) (l_from_new_2) (0)))
  **  (IntArray.missing_i to_new (Znth out_i l_edge_parent 0) 0 (2 * m ) l_to_new_2 )
  **  (((to_new + ((Znth out_i l_edge_parent 0) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((Znth out_i l_edge_parent 0)) (l_to_new_2) (0)))
  **  (IntArray.missing_i weight_new (Znth out_i l_edge_parent 0) 0 (2 * m ) l_weight_new_2 )
  **  (((weight_new + ((Znth out_i l_edge_parent 0) * sizeof(INT)))) # Int  |-> ((@Znth Z) ((Znth out_i l_edge_parent 0)) (l_weight_new_2) (0)))
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.missing_i edge_parent out_i 0 n l_edge_parent_2 )
  **  (((edge_parent + (out_i * sizeof(INT)))) # Int  |-> ((@Znth Z) (out_i) (l_edge_parent_2) (0)))
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z)  (PreH1 : (mst_idx < (n - 1 ))) (PreH2 : ((Znth out_i l_edge_parent 0) < (2 * m ))) (PreH3 : (0 <= (Znth out_i l_edge_parent 0))) (PreH4 : ((Znth out_i l_edge_parent 0) <> (-1))) (PreH5 : (out_i < n)) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= out_i)) (PreH15 : (out_i <= n)) (PreH16 : (mst_idx <= (n - 1 ))) (PreH17 : (mst_idx = (out_i - 1 ))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH20 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH21 : (array_graph n m lf lt lw g )) (PreH22 : (PrimEnv g src )) (PreH23 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH24 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH25 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH26 : (growing_subgraph_state g s )) (PreH27 : (visited_matches_state g s l_visited )) (PreH28 : ((state_vertex_count (s)) = n)) (PreH29 : (selected_edges_match_state g src s l_edge_parent )) (PreH30 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH31 : (prim_state_graph_matches rg s )) (PreH32 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH33 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH34 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH35 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (queue_map_2: partial_map)  (s_2: St)  (rg_2: G) ,
  “ (((@Znth Z) ((Znth out_i l_edge_parent 0)) (l_weight_new) (0)) = (Znth (Znth out_i l_edge_parent 0) l_weight_new 0)) ”
  &&  “ (((@Znth Z) ((Znth out_i l_edge_parent 0)) (l_to_new) (0)) = (Znth (Znth out_i l_edge_parent 0) l_to_new 0)) ”
  &&  “ (((@Znth Z) ((Znth out_i l_edge_parent 0)) (l_from_new) (0)) = (Znth (Znth out_i l_edge_parent 0) l_from_new 0)) ”
  &&  “ (((@Znth Z) (out_i) (l_edge_parent) (0)) = (Znth out_i l_edge_parent 0)) ”
  &&  “ ((Znth out_i l_edge_parent 0) = ((@Znth Z) (out_i) (l_edge_parent) (0))) ”
  &&  “ (prim_heap_done_state g 0 s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent ) ”
  &&  “ (prim_state_graph_matches rg_2 s ) ”
  &&  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) (out_i - 1 ) l_out_u l_out_v l_out_wt g rg_2 l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  emp
).

Definition prim_forward_star_heap_entail_wit_23 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_wt 0 (mst_idx + 1 ) ((@app Z) (l_out_wt) (((@cons Z) ((Znth edge_id l_weight_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  EX (l_first_2: (@list Z))  (l_link_2: (@list Z))  (l_from_new_2: (@list Z))  (l_to_new_2: (@list Z))  (l_weight_new_2: (@list Z))  (l_lowcost_2: (@list Z))  (l_visited_2: (@list Z))  (l_edge_parent_2: (@list Z))  (l_out_u_2: (@list Z))  (l_out_v_2: (@list Z))  (l_out_wt_2: (@list Z))  (queue_map_2: partial_map)  (s_2: St)  (rg_2: G) ,
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= (out_i + 1 )) ”
  &&  “ ((out_i + 1 ) <= n) ”
  &&  “ ((mst_idx + 1 ) <= (n - 1 )) ”
  &&  “ ((mst_idx + 1 ) = ((out_i + 1 ) - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new_2 l_first_2 l_link_2 ) ”
  &&  “ (prim_heap_done_state g src s_2 l_lowcost_2 l_visited_2 l_edge_parent_2 queue_map_2 X ) ”
  &&  “ (growing_subgraph_state g s_2 ) ”
  &&  “ (visited_matches_state g s_2 l_visited_2 ) ”
  &&  “ ((state_vertex_count (s_2)) = n) ”
  &&  “ (selected_edges_match_state g src s_2 l_edge_parent_2 ) ”
  &&  “ (lowcost_parent_match g s_2 l_lowcost_2 l_edge_parent_2 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg_2 s_2 ) ”
  &&  “ (prim_result_graph_matches_array_prefix n (mst_idx + 1 ) l_out_u_2 l_out_v_2 l_out_wt_2 g rg_2 l_edge_parent_2 l_from_new_2 l_to_new_2 l_weight_new_2 ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent_2) (0))) /\ (((@Znth Z) (v) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ (((out_i + 1 ) < n) -> ((0 <= ((@Znth Z) ((out_i + 1 )) (l_edge_parent_2) (0))) /\ (((@Znth Z) ((out_i + 1 )) (l_edge_parent_2) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) l_out_u_2 )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) l_out_v_2 )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.seg out_wt 0 (mst_idx + 1 ) l_out_wt_2 )
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new_2 )
  **  (IntArray.full to_new (2 * m ) l_to_new_2 )
  **  (IntArray.full weight_new (2 * m ) l_weight_new_2 )
  **  (IntArray.full first n l_first_2 )
  **  (IntArray.full link (2 * m ) l_link_2 )
  **  (IntArray.full lowcost n l_lowcost_2 )
  **  (IntArray.full visited n l_visited_2 )
  **  (IntArray.full edge_parent n l_edge_parent_2 )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_2 heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  TT && emp 
|--
  EX (queue_map_2: partial_map)  (s_2: St)  (rg_2: G) ,
  “ (1 <= (out_i + 1 )) ”
  &&  “ ((out_i + 1 ) <= (state_vertex_count (s))) ”
  &&  “ (((out_i - 1 ) + 1 ) <= ((state_vertex_count (s)) - 1 )) ”
  &&  “ (((out_i - 1 ) + 1 ) = ((out_i + 1 ) - 1 )) ”
  &&  “ (prim_heap_done_state g 0 s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (selected_edges_match_state g 0 s l_edge_parent ) ”
  &&  “ (prim_state_graph_matches rg_2 s ) ”
  &&  “ (prim_result_graph_matches_array_prefix (state_vertex_count (s)) ((out_i - 1 ) + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (((@Znth Z) (out_i) (l_edge_parent) (0))) (l_from_new) (0))) ((@nil Z))))) ((@app Z) (l_out_v) (((@cons Z) ((Znth ((@Znth Z) (out_i) (l_edge_parent) (0)) l_to_new 0)) ((@nil Z))))) ((@app Z) (l_out_wt) (((@cons Z) ((Znth ((@Znth Z) (out_i) (l_edge_parent) (0)) l_weight_new 0)) ((@nil Z))))) g rg_2 l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ (((out_i + 1 ) < (state_vertex_count (s))) -> ((0 <= ((@Znth Z) ((out_i + 1 )) (l_edge_parent) (0))) /\ (((@Znth Z) ((out_i + 1 )) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  emp
).

Definition prim_forward_star_heap_return_wit_1 :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (out_i >= n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1 ))) (PreH14 : (mst_idx = (out_i - 1 ))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent )) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH28 : (prim_state_graph_matches rg s )) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH30 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> out_u)
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> out_v)
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> out_wt)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg_2: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg_2 ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z) (retval: Z)  (PreH1 : (retval <> 0)) (PreH2 : (out_i >= n)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (1 <= out_i)) (PreH12 : (out_i <= n)) (PreH13 : (mst_idx <= (n - 1 ))) (PreH14 : (mst_idx = (out_i - 1 ))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : (growing_subgraph_state g s )) (PreH24 : (visited_matches_state g s l_visited )) (PreH25 : ((state_vertex_count (s)) = n)) (PreH26 : (selected_edges_match_state g src s l_edge_parent )) (PreH27 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH28 : (prim_state_graph_matches rg s )) (PreH29 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH30 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH32 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  EX (rg_2: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z)) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n l_out_u l_out_v l_out_wt g rg_2 ) ”
  &&  “ (retval <> 0) ”
  &&  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )
).

Definition prim_forward_star_heap_partial_solve_wit_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((n - 1 ) > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
.

Definition prim_forward_star_heap_partial_solve_wit_2 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((n - 1 ) > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
.

Definition prim_forward_star_heap_partial_solve_wit_3 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((n - 1 ) > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
.

Definition prim_forward_star_heap_partial_solve_wit_4 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((2 * m ) > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
.

Definition prim_forward_star_heap_partial_solve_wit_5 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_4 (2 * m ) )
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((2 * m ) > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval_4 (2 * m ) )
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
.

Definition prim_forward_star_heap_partial_solve_wit_6 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (retval: Z) (retval_2: Z) (retval_3: Z) (retval_4: Z) (retval_5: Z)  (PreH1 : (src = 0)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH9 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH10 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH11 : (array_graph n m lf lt lw g )) (PreH12 : (PrimEnv g src )) (PreH13 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_5 (2 * m ) )
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
|--
  “ ((2 * m ) > 0) ”
  &&  “ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval_5 (2 * m ) )
  **  (IntArray.undef_full retval_4 (2 * m ) )
  **  (IntArray.undef_full retval_3 (n - 1 ) )
  **  (IntArray.undef_full retval_2 (n - 1 ) )
  **  (IntArray.undef_full retval (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
.

Definition prim_forward_star_heap_partial_solve_wit_7 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.undef_seg from_new (2 * i ) (2 * m ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((from_arr + (i * sizeof(INT)))) # Int  |-> (Znth i lf 0))
  **  (IntArray.missing_i from_arr i 0 m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.undef_seg from_new (2 * i ) (2 * m ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
.

Definition prim_forward_star_heap_partial_solve_wit_8 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.undef_seg from_new (2 * i ) (2 * m ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((from_new + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
.

Definition prim_forward_star_heap_partial_solve_wit_9 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((to_arr + (i * sizeof(INT)))) # Int  |-> (Znth i lt 0))
  **  (IntArray.missing_i to_arr i 0 m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
.

Definition prim_forward_star_heap_partial_solve_wit_10 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((to_new + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
.

Definition prim_forward_star_heap_partial_solve_wit_11 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((weight_arr + (i * sizeof(INT)))) # Int  |-> (Znth i lw 0))
  **  (IntArray.missing_i weight_arr i 0 m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
.

Definition prim_forward_star_heap_partial_solve_wit_12 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((weight_new + ((2 * i ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
.

Definition prim_forward_star_heap_partial_solve_wit_13 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((to_arr + (i * sizeof(INT)))) # Int  |-> (Znth i lt 0))
  **  (IntArray.missing_i to_arr i 0 m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
.

Definition prim_forward_star_heap_partial_solve_wit_14 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((from_new + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.seg from_new 0 ((2 * i ) + 1 ) ((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
.

Definition prim_forward_star_heap_partial_solve_wit_15 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((from_arr + (i * sizeof(INT)))) # Int  |-> (Znth i lf 0))
  **  (IntArray.missing_i from_arr i 0 m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
.

Definition prim_forward_star_heap_partial_solve_wit_16 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((to_new + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 ((2 * i ) + 1 ) ((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
.

Definition prim_forward_star_heap_partial_solve_wit_17 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((weight_arr + (i * sizeof(INT)))) # Int  |-> (Znth i lw 0))
  **  (IntArray.missing_i weight_arr i 0 m lw )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
.

Definition prim_forward_star_heap_partial_solve_wit_18 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i < m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg weight_new ((2 * i ) + 1 ) (2 * m ) )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
|--
  “ (i < m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((weight_new + (((2 * i ) + 1 ) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg weight_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg to_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_to_new_prefix) (((@cons Z) ((Znth i lt 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lf 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg to_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.seg from_new 0 (((2 * i ) + 1 ) + 1 ) ((@app Z) (((@app Z) (l_from_new_prefix) (((@cons Z) ((Znth i lf 0)) ((@nil Z)))))) (((@cons Z) ((Znth i lt 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg from_new (((2 * i ) + 1 ) + 1 ) (2 * m ) )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.seg weight_new 0 ((2 * i ) + 1 ) ((@app Z) (l_weight_new_prefix) (((@cons Z) ((Znth i lw 0)) ((@nil Z))))) )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
.

Definition prim_forward_star_heap_partial_solve_wit_19 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.undef_seg from_new (2 * i ) (2 * m ) )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.undef_seg to_new (2 * i ) (2 * m ) )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
  **  (IntArray.undef_seg weight_new (2 * i ) (2 * m ) )
|--
  “ (n > 0) ”
  &&  “ (i >= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
.

Definition prim_forward_star_heap_partial_solve_wit_20 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new_prefix: (@list Z)) (l_to_new_prefix: (@list Z)) (l_weight_new_prefix: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (retval: Z)  (PreH1 : (i >= m)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= m)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
|--
  “ ((2 * m ) > 0) ”
  &&  “ (i >= m) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= m) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph_prefix i g l_from_new_prefix l_to_new_prefix l_weight_new_prefix ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.seg from_new 0 (2 * i ) l_from_new_prefix )
  **  (IntArray.seg to_new 0 (2 * i ) l_to_new_prefix )
  **  (IntArray.seg weight_new 0 (2 * i ) l_weight_new_prefix )
.

Definition prim_forward_star_heap_partial_solve_wit_21 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.seg first 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg first i n )
  **  (IntArray.undef_full link (2 * m ) )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((first + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg first (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.seg first 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_full link (2 * m ) )
.

Definition prim_forward_star_heap_partial_solve_wit_22 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg link i (2 * m ) )
|--
  “ (i < (2 * m )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((link + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg link (i + 1 ) (2 * m ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.seg link 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_23 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i < (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (i < (2 * m )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((from_new + (i * sizeof(INT)))) # Int  |-> (Znth i l_from_new 0))
  **  (IntArray.missing_i from_new i 0 (2 * m ) l_from_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_24 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * m )) ”
  &&  “ (u = ((@Znth Z) (i) (l_from_new) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((first + (u * sizeof(INT)))) # Int  |-> (Znth u l_first 0))
  **  (IntArray.missing_i first u 0 n l_first )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_25 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full first n l_first )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * m )) ”
  &&  “ (u = ((@Znth Z) (i) (l_from_new) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((first + (u * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i first u 0 n l_first )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_26 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (u: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (0 <= i)) (PreH9 : (i < (2 * m ))) (PreH10 : (u = ((@Znth Z) (i) (l_from_new) (0)))) (PreH11 : (0 <= u)) (PreH12 : (u < n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full first n ((@replace_Znth Z) (u) (i) (l_first)) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i < (2 * m )) ”
  &&  “ (u = ((@Znth Z) (i) (l_from_new) (0))) ”
  &&  “ (0 <= u) ”
  &&  “ (u < n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((link + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i link i 0 (2 * m ) l_link )
  **  (IntArray.full first n ((@replace_Znth Z) (u) (i) (l_first)) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new ((@Zlength Z) (l_from_new)) l_from_new )
  **  (IntArray.full to_new ((@Zlength Z) (l_to_new)) l_to_new )
  **  (IntArray.full weight_new ((@Zlength Z) (l_weight_new)) l_weight_new )
.

Definition prim_forward_star_heap_partial_solve_wit_27 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (n > 0) ”
  &&  “ (i >= (2 * m )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_28 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (retval: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (n > 0) ”
  &&  “ (i >= (2 * m )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_29 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i >= (2 * m ))) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= (2 * m ))) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_2 n )
  **  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
|--
  “ (n > 0) ”
  &&  “ (i >= (2 * m )) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= (2 * m )) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_inserted_vertex_directed_edges g i l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval_2 n )
  **  (IntArray.undef_full retval n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_30 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((visited + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
.

Definition prim_forward_star_heap_partial_solve_wit_31 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((lowcost + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
.

Definition prim_forward_star_heap_partial_solve_wit_32 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((edge_parent + (i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg edge_parent (i + 1 ) n )
  **  (IntArray.seg lowcost 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (1000000000) (i))) (((@cons Z) (1000000000) ((@nil Z))))) )
  **  (IntArray.undef_seg lowcost (i + 1 ) n )
  **  (IntArray.seg visited 0 (i + 1 ) ((@app Z) (((@repeat_Z Z) (0) (i))) (((@cons Z) (0) ((@nil Z))))) )
  **  (IntArray.undef_seg visited (i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_33 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.undef_seg lowcost i n )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.undef_seg visited i n )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
  **  (IntArray.undef_seg edge_parent i n )
|--
  “ (((2 * m ) + 2 ) > 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_34 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (retval: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  “ (((2 * m ) + 2 ) > 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_35 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (retval: Z) (retval_2: Z)  (PreH1 : (i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (0 <= i)) (PreH10 : (i <= n)) (PreH11 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH12 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH14 : (array_graph n m lf lt lw g )) (PreH15 : (PrimEnv g src )) (PreH16 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH17 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH18 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.undef_full retval_2 ((2 * m ) + 2 ) )
  **  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
|--
  “ (n > 0) ”
  &&  “ (i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (0 <= i) ”
  &&  “ (i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.undef_full retval_2 ((2 * m ) + 2 ) )
  **  (IntArray.undef_full retval ((2 * m ) + 2 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.seg lowcost 0 i ((@repeat_Z Z) (1000000000) (i)) )
  **  (IntArray.seg visited 0 i ((@repeat_Z Z) (0) (i)) )
  **  (IntArray.seg edge_parent 0 i ((@repeat_Z Z) ((-1)) (i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_36 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
  **  (IntArray.undef_seg heap_pos pos_i n )
|--
  “ (pos_i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (heap_size = 0) ”
  &&  “ (0 <= pos_i) ”
  &&  “ (pos_i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((heap_pos + (pos_i * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg heap_pos (pos_i + 1 ) n )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_37 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (heap_capacity_2: Z) (heap_size: Z) (pos_i: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_cost: Z) (heap_vertex: Z) (heap_pos: Z)  (PreH1 : (pos_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (heap_size = 0)) (PreH11 : (0 <= pos_i)) (PreH12 : (pos_i <= n)) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
  **  (IntArray.undef_seg heap_pos pos_i n )
|--
  “ (pos_i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (heap_size = 0) ”
  &&  “ (0 <= pos_i) ”
  &&  “ (pos_i <= n) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (((lowcost + (0 * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lowcost 0 0 n ((@repeat_Z Z) (1000000000) (n)) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (IntArray.undef_seg heap_cost 0 heap_capacity_2 )
  **  (IntArray.undef_seg heap_vertex 0 heap_capacity_2 )
  **  (IntArray.seg heap_pos 0 pos_i ((@repeat_Z Z) ((-1)) (pos_i)) )
.

Definition prim_forward_star_heap_partial_solve_wit_38_pure :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (heap_capacity_2 <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (heap_size >= INT_MIN)) (PreH6 : (heap_capacity_2 >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m ) + 2 ) < INT_MAX)) (PreH13 : (((4 * m ) + 6 ) < INT_MAX)) (PreH14 : (((2 * m ) + 2 ) <= 100000)) (PreH15 : (src = 0)) (PreH16 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH17 : (heap_size = 0)) (PreH18 : (queue_map_empty = partial_map_empty)) (PreH19 : (partial_map_absent queue_map_empty src )) (PreH20 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH28 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
).

Definition prim_forward_star_heap_partial_solve_wit_38_pure_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (heap_capacity_2 <= INT_MAX)) (PreH3 : (m <= INT_MAX)) (PreH4 : (n <= INT_MAX)) (PreH5 : (heap_size >= INT_MIN)) (PreH6 : (heap_capacity_2 >= INT_MIN)) (PreH7 : (m >= INT_MIN)) (PreH8 : (n >= INT_MIN)) (PreH9 : (2 <= n)) (PreH10 : (n < INT_MAX)) (PreH11 : (1 <= m)) (PreH12 : (((2 * m ) + 2 ) < INT_MAX)) (PreH13 : (((4 * m ) + 6 ) < INT_MAX)) (PreH14 : (((2 * m ) + 2 ) <= 100000)) (PreH15 : (src = 0)) (PreH16 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH17 : (heap_size = 0)) (PreH18 : (queue_map_empty = partial_map_empty)) (PreH19 : (partial_map_absent queue_map_empty src )) (PreH20 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH28 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
.

Definition prim_forward_star_heap_partial_solve_wit_38_aux :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (queue_map_initial: partial_map) (heap_capacity_2: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (heap_size = 0)) (PreH10 : (queue_map_empty = partial_map_empty)) (PreH11 : (partial_map_absent queue_map_empty src )) (PreH12 : (prim_queue_map_initial queue_map_empty queue_map_initial src 0 )) (PreH13 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH14 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH16 : (array_graph n m lf lt lw g )) (PreH17 : (PrimEnv g src )) (PreH18 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH19 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH20 : ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
|--
  “ (0 <= heap_size) ”
  &&  “ (heap_size < heap_capacity_2) ”
  &&  “ (heap_capacity_2 <= heap_capacity) ”
  &&  “ (0 <= 0) ”
  &&  “ (0 < n) ”
  &&  “ (partial_map_absent queue_map_empty 0 ) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (heap_size = 0) ”
  &&  “ (queue_map_empty = partial_map_empty) ”
  &&  “ (partial_map_absent queue_map_empty src ) ”
  &&  “ (prim_queue_map_initial queue_map_empty queue_map_initial src 0 ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_empty heap_size )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n ((@replace_Znth Z) (0) (0) (((@repeat_Z Z) (1000000000) (n)))) )
  **  (IntArray.full visited n ((@repeat_Z Z) (0) (n)) )
  **  (IntArray.full edge_parent n ((@repeat_Z Z) ((-1)) (n)) )
.

Definition prim_forward_star_heap_partial_solve_wit_38 := prim_forward_star_heap_partial_solve_wit_38_pure -> prim_forward_star_heap_partial_solve_wit_38_aux.

Definition prim_forward_star_heap_partial_solve_wit_39_pure :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (chosen < n)) (PreH2 : (heap_size > 0)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (heap_capacity_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (heap_size >= INT_MIN)) (PreH7 : (chosen >= INT_MIN)) (PreH8 : (heap_capacity_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (chosen < n)) (PreH12 : (heap_size > 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (((2 * m ) + 2 ) < INT_MAX)) (PreH17 : (((4 * m ) + 6 ) < INT_MAX)) (PreH18 : (((2 * m ) + 2 ) <= 100000)) (PreH19 : (src = 0)) (PreH20 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH21 : (0 <= chosen)) (PreH22 : (chosen <= n)) (PreH23 : (0 <= heap_size)) (PreH24 : (heap_size <= heap_capacity_2)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH28 : (array_graph n m lf lt lw g )) (PreH29 : (PrimEnv g src )) (PreH30 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH31 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH32 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH33 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
).

Definition prim_forward_star_heap_partial_solve_wit_39_pure_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (heap_size <= INT_MAX)) (PreH2 : (chosen <= INT_MAX)) (PreH3 : (heap_capacity_2 <= INT_MAX)) (PreH4 : (m <= INT_MAX)) (PreH5 : (n <= INT_MAX)) (PreH6 : (heap_size >= INT_MIN)) (PreH7 : (chosen >= INT_MIN)) (PreH8 : (heap_capacity_2 >= INT_MIN)) (PreH9 : (m >= INT_MIN)) (PreH10 : (n >= INT_MIN)) (PreH11 : (chosen < n)) (PreH12 : (heap_size > 0)) (PreH13 : (2 <= n)) (PreH14 : (n < INT_MAX)) (PreH15 : (1 <= m)) (PreH16 : (((2 * m ) + 2 ) < INT_MAX)) (PreH17 : (((4 * m ) + 6 ) < INT_MAX)) (PreH18 : (((2 * m ) + 2 ) <= 100000)) (PreH19 : (src = 0)) (PreH20 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH21 : (0 <= chosen)) (PreH22 : (chosen <= n)) (PreH23 : (0 <= heap_size)) (PreH24 : (heap_size <= heap_capacity_2)) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH26 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH27 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH28 : (array_graph n m lf lt lw g )) (PreH29 : (PrimEnv g src )) (PreH30 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH31 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH32 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH33 : ((chosen < n) -> (heap_size > 0))),
  ((( &( "min" ) )) # Int  |->_)
  **  ((( &( "minIndex" ) )) # Int  |->_)
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  (IntArray.full lowcost n l_lowcost )
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  (IntArray.full visited n l_visited )
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  (IntArray.full edge_parent n l_edge_parent )
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
.

Definition prim_forward_star_heap_partial_solve_wit_39_aux :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (s: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (chosen < n)) (PreH2 : (heap_size > 0)) (PreH3 : (2 <= n)) (PreH4 : (n < INT_MAX)) (PreH5 : (1 <= m)) (PreH6 : (((2 * m ) + 2 ) < INT_MAX)) (PreH7 : (((4 * m ) + 6 ) < INT_MAX)) (PreH8 : (((2 * m ) + 2 ) <= 100000)) (PreH9 : (src = 0)) (PreH10 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH11 : (0 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= heap_size)) (PreH14 : (heap_size <= heap_capacity_2)) (PreH15 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH16 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH17 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH18 : (array_graph n m lf lt lw g )) (PreH19 : (PrimEnv g src )) (PreH20 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH21 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH22 : (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X )) (PreH23 : ((chosen < n) -> (heap_size > 0))),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (1 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (heap_capacity_2 <= heap_capacity) ”
  &&  “ (chosen < n) ”
  &&  “ (heap_size > 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_loop_state g src chosen s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ ((chosen < n) -> (heap_size > 0)) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
.

Definition prim_forward_star_heap_partial_solve_wit_39 := prim_forward_star_heap_partial_solve_wit_39_pure -> prim_forward_star_heap_partial_solve_wit_39_aux.

Definition prim_forward_star_heap_partial_solve_wit_40 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge < (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((to_new + (current_edge * sizeof(INT)))) # Int  |-> (Znth current_edge l_to_new 0))
  **  (IntArray.missing_i to_new current_edge 0 (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_41 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (current_edge < (2 * m ))) (PreH2 : (0 <= current_edge)) (PreH3 : (current_edge <> (-1))) (PreH4 : (2 <= n)) (PreH5 : (n < INT_MAX)) (PreH6 : (1 <= m)) (PreH7 : (((2 * m ) + 2 ) < INT_MAX)) (PreH8 : (((4 * m ) + 6 ) < INT_MAX)) (PreH9 : (((2 * m ) + 2 ) <= 100000)) (PreH10 : (src = 0)) (PreH11 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH12 : (1 <= chosen)) (PreH13 : (chosen <= n)) (PreH14 : (0 <= heap_size)) (PreH15 : (heap_size <= heap_capacity_2)) (PreH16 : (0 <= selected)) (PreH17 : (selected < n)) (PreH18 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH19 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH22 : (array_graph n m lf lt lw g )) (PreH23 : (PrimEnv g src )) (PreH24 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH25 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((weight_new + (current_edge * sizeof(INT)))) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.missing_i weight_new current_edge 0 (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_42 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_to_new 0) < n)) (PreH2 : (0 <= (Znth current_edge l_to_new 0))) (PreH3 : (current_edge < (2 * m ))) (PreH4 : (0 <= current_edge)) (PreH5 : (current_edge <> (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : (0 <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((visited + ((Znth current_edge l_to_new 0) * sizeof(INT)))) # Int  |-> (Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0))
  **  (IntArray.missing_i visited (Znth current_edge l_to_new 0) 0 n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_43 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH2 : ((Znth current_edge l_to_new 0) < n)) (PreH3 : (0 <= (Znth current_edge l_to_new 0))) (PreH4 : (current_edge < (2 * m ))) (PreH5 : (0 <= current_edge)) (PreH6 : (current_edge <> (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m ) + 2 ) < INT_MAX)) (PreH11 : (((4 * m ) + 6 ) < INT_MAX)) (PreH12 : (((2 * m ) + 2 ) <= 100000)) (PreH13 : (src = 0)) (PreH14 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : (0 <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : (0 <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g )) (PreH26 : (PrimEnv g src )) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((lowcost + ((Znth current_edge l_to_new 0) * sizeof(INT)))) # Int  |-> (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))
  **  (IntArray.missing_i lowcost (Znth current_edge l_to_new 0) 0 n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_44 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0)) ”
  &&  “ ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((lowcost + ((Znth current_edge l_to_new 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i lowcost (Znth current_edge l_to_new 0) 0 n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_45 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0)) ”
  &&  “ ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((edge_parent + ((Znth current_edge l_to_new 0) * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i edge_parent (Znth current_edge l_to_new 0) 0 n l_edge_parent_cur )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_46_pure :=
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) ) ”
  &&  “ (((2 * m ) + 2 ) <= heap_capacity) ”
  &&  “ (heap_size < ((2 * m ) + 2 )) ”
) \/
(
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new 0) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new 0) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new 0) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new 0) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH20 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH21 : ((Znth current_edge l_to_new 0) < n)) (PreH22 : (0 <= (Znth current_edge l_to_new 0))) (PreH23 : (current_edge < (2 * m ))) (PreH24 : (0 <= current_edge)) (PreH25 : (current_edge <> (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m ) + 2 ) < INT_MAX)) (PreH30 : (((4 * m ) + 6 ) < INT_MAX)) (PreH31 : (((2 * m ) + 2 ) <= 100000)) (PreH32 : (src = 0)) (PreH33 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : (0 <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : (0 <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g )) (PreH45 : (PrimEnv g src )) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (heap_size < ((2 * m ) + 2 )) ”
  &&  “ (((2 * m ) + 2 ) <= heap_capacity) ”
  &&  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) ) ”
).

Definition prim_forward_star_heap_partial_solve_wit_46_pure_split_goal_1 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new 0) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new 0) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new 0) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new 0) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH20 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH21 : ((Znth current_edge l_to_new 0) < n)) (PreH22 : (0 <= (Znth current_edge l_to_new 0))) (PreH23 : (current_edge < (2 * m ))) (PreH24 : (0 <= current_edge)) (PreH25 : (current_edge <> (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m ) + 2 ) < INT_MAX)) (PreH30 : (((4 * m ) + 6 ) < INT_MAX)) (PreH31 : (((2 * m ) + 2 ) <= 100000)) (PreH32 : (src = 0)) (PreH33 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : (0 <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : (0 <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g )) (PreH45 : (PrimEnv g src )) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (heap_size < ((2 * m ) + 2 )) ”
.

Definition prim_forward_star_heap_partial_solve_wit_46_pure_split_goal_2 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new 0) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new 0) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new 0) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new 0) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH20 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH21 : ((Znth current_edge l_to_new 0) < n)) (PreH22 : (0 <= (Znth current_edge l_to_new 0))) (PreH23 : (current_edge < (2 * m ))) (PreH24 : (0 <= current_edge)) (PreH25 : (current_edge <> (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m ) + 2 ) < INT_MAX)) (PreH30 : (((4 * m ) + 6 ) < INT_MAX)) (PreH31 : (((2 * m ) + 2 ) <= 100000)) (PreH32 : (src = 0)) (PreH33 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : (0 <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : (0 <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g )) (PreH45 : (PrimEnv g src )) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (((2 * m ) + 2 ) <= heap_capacity) ”
.

Definition prim_forward_star_heap_partial_solve_wit_46_pure_split_goal_3 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (min <= INT_MAX)) (PreH2 : (current_edge <= INT_MAX)) (PreH3 : (heap_size <= INT_MAX)) (PreH4 : (chosen <= INT_MAX)) (PreH5 : (heap_capacity_2 <= INT_MAX)) (PreH6 : (m <= INT_MAX)) (PreH7 : (n <= INT_MAX)) (PreH8 : ((Znth current_edge l_to_new 0) <= INT_MAX)) (PreH9 : ((Znth current_edge l_weight_new 0) <= INT_MAX)) (PreH10 : (min >= INT_MIN)) (PreH11 : (current_edge >= INT_MIN)) (PreH12 : (heap_size >= INT_MIN)) (PreH13 : (chosen >= INT_MIN)) (PreH14 : (heap_capacity_2 >= INT_MIN)) (PreH15 : (m >= INT_MIN)) (PreH16 : (n >= INT_MIN)) (PreH17 : ((Znth current_edge l_to_new 0) >= INT_MIN)) (PreH18 : ((Znth current_edge l_weight_new 0) >= INT_MIN)) (PreH19 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH20 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH21 : ((Znth current_edge l_to_new 0) < n)) (PreH22 : (0 <= (Znth current_edge l_to_new 0))) (PreH23 : (current_edge < (2 * m ))) (PreH24 : (0 <= current_edge)) (PreH25 : (current_edge <> (-1))) (PreH26 : (2 <= n)) (PreH27 : (n < INT_MAX)) (PreH28 : (1 <= m)) (PreH29 : (((2 * m ) + 2 ) < INT_MAX)) (PreH30 : (((4 * m ) + 6 ) < INT_MAX)) (PreH31 : (((2 * m ) + 2 ) <= 100000)) (PreH32 : (src = 0)) (PreH33 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH34 : (1 <= chosen)) (PreH35 : (chosen <= n)) (PreH36 : (0 <= heap_size)) (PreH37 : (heap_size <= heap_capacity_2)) (PreH38 : (0 <= selected)) (PreH39 : (selected < n)) (PreH40 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH41 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH42 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH43 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH44 : (array_graph n m lf lt lw g )) (PreH45 : (PrimEnv g src )) (PreH46 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH47 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  ((( &( "edge_weight" ) )) # Int  |-> (Znth current_edge l_weight_new 0))
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  ((( &( "to_node" ) )) # Int  |-> (Znth current_edge l_to_new 0))
  **  ((( &( "n" ) )) # Int  |-> n)
  **  ((( &( "m" ) )) # Int  |-> m)
  **  ((( &( "heap_capacity" ) )) # Int  |-> heap_capacity_2)
  **  ((( &( "chosen" ) )) # Int  |-> chosen)
  **  ((( &( "heap_size" ) )) # Int  |-> heap_size)
  **  ((( &( "cur_edge" ) )) # Int  |-> current_edge)
  **  ((( &( "from_arr" ) )) # Ptr  |-> from_arr)
  **  ((( &( "to_arr" ) )) # Ptr  |-> to_arr)
  **  ((( &( "weight_arr" ) )) # Ptr  |-> weight_arr)
  **  ((( &( "min" ) )) # Int  |-> min)
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  ((( &( "out_u" ) )) # Ptr  |-> out_u)
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  ((( &( "out_v" ) )) # Ptr  |-> out_v)
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  ((( &( "out_wt" ) )) # Ptr  |-> out_wt)
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  ((( &( "from_new" ) )) # Ptr  |-> from_new)
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  ((( &( "to_new" ) )) # Ptr  |-> to_new)
  **  ((( &( "weight_new" ) )) # Ptr  |-> weight_new)
  **  ((( &( "first" ) )) # Ptr  |-> first)
  **  (IntArray.full first n l_first )
  **  ((( &( "link" ) )) # Ptr  |-> link)
  **  (IntArray.full link (2 * m ) l_link )
  **  ((( &( "lowcost" ) )) # Ptr  |-> lowcost)
  **  ((( &( "visited" ) )) # Ptr  |-> visited)
  **  ((( &( "edge_parent" ) )) # Ptr  |-> edge_parent)
  **  ((( &( "heap_pos" ) )) # Ptr  |-> heap_pos)
  **  ((( &( "heap_vertex" ) )) # Ptr  |-> heap_vertex)
  **  ((( &( "heap_cost" ) )) # Ptr  |-> heap_cost)
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  ((( &( "minIndex" ) )) # Int  |->_)
|--
  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) ) ”
.

Definition prim_forward_star_heap_partial_solve_wit_46_aux :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ (0 <= heap_size) ”
  &&  “ (heap_size < heap_capacity_2) ”
  &&  “ (heap_capacity_2 <= heap_capacity) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (partial_map_update_or_add_pre queue_map_cur (Znth current_edge l_to_new 0) (Znth current_edge l_weight_new 0) ) ”
  &&  “ ((Znth current_edge l_weight_new 0) < (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0)) ”
  &&  “ ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
  **  (IntArray.full edge_parent n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) (current_edge) (l_edge_parent_cur)) )
  **  (IntArray.full lowcost n ((@replace_Znth Z) ((Znth current_edge l_to_new 0)) ((Znth current_edge l_weight_new 0)) (l_lowcost_cur)) )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
.

Definition prim_forward_star_heap_partial_solve_wit_46 := prim_forward_star_heap_partial_solve_wit_46_pure -> prim_forward_star_heap_partial_solve_wit_46_aux.

Definition prim_forward_star_heap_partial_solve_wit_47 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (queue_map_cur: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_lowcost_next: (@list Z)) (l_edge_parent_next: (@list Z)) (queue_map_before: partial_map) (queue_map_cur_2: partial_map) (queue_map_next: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (heap_size: Z) (chosen: Z) (cur_edge: Z) (to_node: Z) (edge_weight: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (2 <= n)) (PreH2 : (n < INT_MAX)) (PreH3 : (1 <= m)) (PreH4 : (((2 * m ) + 2 ) < INT_MAX)) (PreH5 : (((4 * m ) + 6 ) < INT_MAX)) (PreH6 : (((2 * m ) + 2 ) <= 100000)) (PreH7 : (src = 0)) (PreH8 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH9 : (0 <= heap_size)) (PreH10 : (heap_size <= heap_capacity_2)) (PreH11 : (1 <= chosen)) (PreH12 : (chosen <= n)) (PreH13 : (0 <= selected)) (PreH14 : (selected < n)) (PreH15 : (0 <= cur_edge)) (PreH16 : (cur_edge < (2 * m ))) (PreH17 : (0 <= to_node)) (PreH18 : (to_node < n)) (PreH19 : (INT_MIN <= edge_weight)) (PreH20 : (edge_weight <= INT_MAX)) (PreH21 : (edge_weight < ((@Znth Z) (to_node) (l_lowcost_cur) (0)))) (PreH22 : (((@Znth Z) (to_node) (((@replace_Znth Z) (selected) (1) (l_visited))) (0)) = 0)) (PreH23 : (current_edge = ((@Znth Z) (cur_edge) (l_link) (0)))) (PreH24 : (to_node = ((@Znth Z) (cur_edge) (l_to_new) (0)))) (PreH25 : (edge_weight = ((@Znth Z) (cur_edge) (l_weight_new) (0)))) (PreH26 : (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight)))) (PreH27 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X )) (PreH28 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH29 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH30 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH31 : (array_graph n m lf lt lw g )) (PreH32 : (PrimEnv g src )) (PreH33 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH34 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_next )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_next )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next heap_size )
|--
  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (0 <= cur_edge) ”
  &&  “ (cur_edge < (2 * m )) ”
  &&  “ (0 <= to_node) ”
  &&  “ (to_node < n) ”
  &&  “ (INT_MIN <= edge_weight) ”
  &&  “ (edge_weight <= INT_MAX) ”
  &&  “ (edge_weight < ((@Znth Z) (to_node) (l_lowcost_cur) (0))) ”
  &&  “ (((@Znth Z) (to_node) (((@replace_Znth Z) (selected) (1) (l_visited))) (0)) = 0) ”
  &&  “ (current_edge = ((@Znth Z) (cur_edge) (l_link) (0))) ”
  &&  “ (to_node = ((@Znth Z) (cur_edge) (l_to_new) (0))) ”
  &&  “ (edge_weight = ((@Znth Z) (cur_edge) (l_weight_new) (0))) ”
  &&  “ (queue_map_next = (partial_map_update_or_add (queue_map_cur_2) (to_node) (edge_weight))) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_next l_edge_parent_next current_edge selected min queue_map_before l_lowcost_next l_edge_parent_next queue_map_next X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((link + (cur_edge * sizeof(INT)))) # Int  |-> (Znth cur_edge l_link 0))
  **  (IntArray.missing_i link cur_edge 0 (2 * m ) l_link )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_next )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_next )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_next heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_48 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) <> 0)) (PreH2 : ((Znth current_edge l_to_new 0) < n)) (PreH3 : (0 <= (Znth current_edge l_to_new 0))) (PreH4 : (current_edge < (2 * m ))) (PreH5 : (0 <= current_edge)) (PreH6 : (current_edge <> (-1))) (PreH7 : (2 <= n)) (PreH8 : (n < INT_MAX)) (PreH9 : (1 <= m)) (PreH10 : (((2 * m ) + 2 ) < INT_MAX)) (PreH11 : (((4 * m ) + 6 ) < INT_MAX)) (PreH12 : (((2 * m ) + 2 ) <= 100000)) (PreH13 : (src = 0)) (PreH14 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH15 : (1 <= chosen)) (PreH16 : (chosen <= n)) (PreH17 : (0 <= heap_size)) (PreH18 : (heap_size <= heap_capacity_2)) (PreH19 : (0 <= selected)) (PreH20 : (selected < n)) (PreH21 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH25 : (array_graph n m lf lt lw g )) (PreH26 : (PrimEnv g src )) (PreH27 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH28 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) <> 0) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int  |-> (Znth current_edge l_link 0))
  **  (IntArray.missing_i link current_edge 0 (2 * m ) l_link )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_49 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 > (Znth current_edge l_to_new 0))) (PreH2 : (current_edge < (2 * m ))) (PreH3 : (0 <= current_edge)) (PreH4 : (current_edge <> (-1))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= chosen)) (PreH14 : (chosen <= n)) (PreH15 : (0 <= heap_size)) (PreH16 : (heap_size <= heap_capacity_2)) (PreH17 : (0 <= selected)) (PreH18 : (selected < n)) (PreH19 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH20 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH23 : (array_graph n m lf lt lw g )) (PreH24 : (PrimEnv g src )) (PreH25 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH26 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ (0 > (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int  |-> (Znth current_edge l_link 0))
  **  (IntArray.missing_i link current_edge 0 (2 * m ) l_link )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_50 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_to_new 0) >= n)) (PreH2 : (0 <= (Znth current_edge l_to_new 0))) (PreH3 : (current_edge < (2 * m ))) (PreH4 : (0 <= current_edge)) (PreH5 : (current_edge <> (-1))) (PreH6 : (2 <= n)) (PreH7 : (n < INT_MAX)) (PreH8 : (1 <= m)) (PreH9 : (((2 * m ) + 2 ) < INT_MAX)) (PreH10 : (((4 * m ) + 6 ) < INT_MAX)) (PreH11 : (((2 * m ) + 2 ) <= 100000)) (PreH12 : (src = 0)) (PreH13 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH14 : (1 <= chosen)) (PreH15 : (chosen <= n)) (PreH16 : (0 <= heap_size)) (PreH17 : (heap_size <= heap_capacity_2)) (PreH18 : (0 <= selected)) (PreH19 : (selected < n)) (PreH20 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH21 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH22 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH24 : (array_graph n m lf lt lw g )) (PreH25 : (PrimEnv g src )) (PreH26 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH27 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth current_edge l_to_new 0) >= n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int  |-> (Znth current_edge l_link 0))
  **  (IntArray.missing_i link current_edge 0 (2 * m ) l_link )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_51 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (queue_map: partial_map) (current_edge: Z) (selected: Z) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_lowcost_cur: (@list Z)) (l_edge_parent_cur: (@list Z)) (queue_map_before: partial_map) (queue_map_cur: partial_map) (s: St) (s_after: St) (heap_capacity_2: Z) (chosen: Z) (heap_size: Z) (min: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : ((Znth current_edge l_weight_new 0) >= (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0))) (PreH2 : ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0)) (PreH3 : ((Znth current_edge l_to_new 0) < n)) (PreH4 : (0 <= (Znth current_edge l_to_new 0))) (PreH5 : (current_edge < (2 * m ))) (PreH6 : (0 <= current_edge)) (PreH7 : (current_edge <> (-1))) (PreH8 : (2 <= n)) (PreH9 : (n < INT_MAX)) (PreH10 : (1 <= m)) (PreH11 : (((2 * m ) + 2 ) < INT_MAX)) (PreH12 : (((4 * m ) + 6 ) < INT_MAX)) (PreH13 : (((2 * m ) + 2 ) <= 100000)) (PreH14 : (src = 0)) (PreH15 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH16 : (1 <= chosen)) (PreH17 : (chosen <= n)) (PreH18 : (0 <= heap_size)) (PreH19 : (heap_size <= heap_capacity_2)) (PreH20 : (0 <= selected)) (PreH21 : (selected < n)) (PreH22 : (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X )) (PreH23 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n)))) (PreH24 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n)))) (PreH25 : forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000)))) (PreH26 : (array_graph n m lf lt lw g )) (PreH27 : (PrimEnv g src )) (PreH28 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH29 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )),
  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
|--
  “ ((Znth current_edge l_weight_new 0) >= (Znth (Znth current_edge l_to_new 0) l_lowcost_cur 0)) ”
  &&  “ ((Znth (Znth current_edge l_to_new 0) ((@replace_Znth Z) (selected) (1) (l_visited)) 0) = 0) ”
  &&  “ ((Znth current_edge l_to_new 0) < n) ”
  &&  “ (0 <= (Znth current_edge l_to_new 0)) ”
  &&  “ (current_edge < (2 * m )) ”
  &&  “ (0 <= current_edge) ”
  &&  “ (current_edge <> (-1)) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= chosen) ”
  &&  “ (chosen <= n) ”
  &&  “ (0 <= heap_size) ”
  &&  “ (heap_size <= heap_capacity_2) ”
  &&  “ (0 <= selected) ”
  &&  “ (selected < n) ”
  &&  “ (prim_heap_scan_state g src chosen s s_after l_from_new l_first l_link l_to_new l_weight_new l_lowcost ((@replace_Znth Z) (selected) (1) (l_visited)) l_edge_parent l_lowcost_cur l_edge_parent_cur current_edge selected min queue_map_before l_lowcost_cur l_edge_parent_cur queue_map_cur X ) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  (((link + (current_edge * sizeof(INT)))) # Int  |-> (Znth current_edge l_link 0))
  **  (IntArray.missing_i link current_edge 0 (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost_cur )
  **  (IntArray.full visited n ((@replace_Znth Z) (selected) (1) (l_visited)) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.undef_full out_u (n - 1 ) )
  **  (IntArray.undef_full out_v (n - 1 ) )
  **  (IntArray.undef_full out_wt (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full edge_parent n l_edge_parent_cur )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map_cur heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_52 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (out_i < n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1 ))) (PreH13 : (mst_idx = (out_i - 1 ))) (PreH14 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent )) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (prim_state_graph_matches rg s )) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH29 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH30 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (out_i < n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i <= n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((edge_parent + (out_i * sizeof(INT)))) # Int  |-> (Znth out_i l_edge_parent 0))
  **  (IntArray.missing_i edge_parent out_i 0 n l_edge_parent )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_53 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.missing_i from_new edge_id 0 (2 * m ) l_from_new )
  **  (((from_new + (edge_id * sizeof(INT)))) # Int  |-> ((@Znth Z) (edge_id) (l_from_new) (0)))
  **  (IntArray.missing_i to_new edge_id 0 (2 * m ) l_to_new )
  **  (((to_new + (edge_id * sizeof(INT)))) # Int  |-> ((@Znth Z) (edge_id) (l_to_new) (0)))
  **  (IntArray.missing_i weight_new edge_id 0 (2 * m ) l_weight_new )
  **  (((weight_new + (edge_id * sizeof(INT)))) # Int  |-> ((@Znth Z) (edge_id) (l_weight_new) (0)))
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.missing_i edge_parent out_i 0 n l_edge_parent )
  **  (((edge_parent + (out_i * sizeof(INT)))) # Int  |-> ((@Znth Z) (out_i) (l_edge_parent) (0)))
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= edge_id) ”
  &&  “ (edge_id < (2 * m )) ”
  &&  “ (mst_idx < (n - 1 )) ”
  &&  “ (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i < n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((out_u + (mst_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.missing_i from_new edge_id 0 (2 * m ) l_from_new )
  **  (((from_new + (edge_id * sizeof(INT)))) # Int  |-> ((@Znth Z) (edge_id) (l_from_new) (0)))
  **  (IntArray.missing_i to_new edge_id 0 (2 * m ) l_to_new )
  **  (((to_new + (edge_id * sizeof(INT)))) # Int  |-> ((@Znth Z) (edge_id) (l_to_new) (0)))
  **  (IntArray.missing_i weight_new edge_id 0 (2 * m ) l_weight_new )
  **  (((weight_new + (edge_id * sizeof(INT)))) # Int  |-> ((@Znth Z) (edge_id) (l_weight_new) (0)))
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.missing_i edge_parent out_i 0 n l_edge_parent )
  **  (((edge_parent + (out_i * sizeof(INT)))) # Int  |-> ((@Znth Z) (out_i) (l_edge_parent) (0)))
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_54 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= edge_id) ”
  &&  “ (edge_id < (2 * m )) ”
  &&  “ (mst_idx < (n - 1 )) ”
  &&  “ (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i < n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((to_new + (edge_id * sizeof(INT)))) # Int  |-> (Znth edge_id l_to_new 0))
  **  (IntArray.missing_i to_new edge_id 0 (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_55 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= edge_id) ”
  &&  “ (edge_id < (2 * m )) ”
  &&  “ (mst_idx < (n - 1 )) ”
  &&  “ (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i < n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((out_v + (mst_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_56 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= edge_id) ”
  &&  “ (edge_id < (2 * m )) ”
  &&  “ (mst_idx < (n - 1 )) ”
  &&  “ (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i < n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((weight_new + (edge_id * sizeof(INT)))) # Int  |-> (Znth edge_id l_weight_new 0))
  **  (IntArray.missing_i weight_new edge_id 0 (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_57 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (edge_id: Z) (mst_idx: Z) (out_i: Z) (heap_capacity_2: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (0 <= edge_id)) (PreH2 : (edge_id < (2 * m ))) (PreH3 : (mst_idx < (n - 1 ))) (PreH4 : (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0)))) (PreH5 : (2 <= n)) (PreH6 : (n < INT_MAX)) (PreH7 : (1 <= m)) (PreH8 : (((2 * m ) + 2 ) < INT_MAX)) (PreH9 : (((4 * m ) + 6 ) < INT_MAX)) (PreH10 : (((2 * m ) + 2 ) <= 100000)) (PreH11 : (src = 0)) (PreH12 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH13 : (1 <= out_i)) (PreH14 : (out_i < n)) (PreH15 : (mst_idx <= (n - 1 ))) (PreH16 : (mst_idx = (out_i - 1 ))) (PreH17 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH18 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH19 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH20 : (array_graph n m lf lt lw g )) (PreH21 : (PrimEnv g src )) (PreH22 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH23 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH24 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH25 : (growing_subgraph_state g s )) (PreH26 : (visited_matches_state g s l_visited )) (PreH27 : ((state_vertex_count (s)) = n)) (PreH28 : (selected_edges_match_state g src s l_edge_parent )) (PreH29 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH30 : (prim_state_graph_matches rg s )) (PreH31 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH32 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH33 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (0 <= edge_id) ”
  &&  “ (edge_id < (2 * m )) ”
  &&  “ (mst_idx < (n - 1 )) ”
  &&  “ (edge_id = ((@Znth Z) (out_i) (l_edge_parent) (0))) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i < n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (((out_wt + (mst_idx * sizeof(INT)))) # Int  |->_)
  **  (IntArray.undef_seg out_wt (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.seg out_v 0 (mst_idx + 1 ) ((@app Z) (l_out_v) (((@cons Z) ((Znth edge_id l_to_new 0)) ((@nil Z))))) )
  **  (IntArray.undef_seg out_v (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.seg out_u 0 (mst_idx + 1 ) ((@app Z) (l_out_u) (((@cons Z) (((@Znth Z) (edge_id) (l_from_new) (0))) ((@nil Z))))) )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.undef_seg out_u (mst_idx + 1 ) (n - 1 ) )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

Definition prim_forward_star_heap_partial_solve_wit_58 :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (X: (unit -> (St -> Prop))) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) (queue_map_empty: partial_map) (l_first: (@list Z)) (l_link: (@list Z)) (l_from_new: (@list Z)) (l_to_new: (@list Z)) (l_weight_new: (@list Z)) (l_lowcost: (@list Z)) (l_visited: (@list Z)) (l_edge_parent: (@list Z)) (l_out_u: (@list Z)) (l_out_v: (@list Z)) (l_out_wt: (@list Z)) (queue_map: partial_map) (s: St) (rg: G) (heap_capacity_2: Z) (out_i: Z) (mst_idx: Z) (out_u: Z) (out_v: Z) (out_wt: Z) (from_new: Z) (to_new: Z) (weight_new: Z) (first: Z) (link: Z) (lowcost: Z) (visited: Z) (edge_parent: Z) (heap_size: Z) (heap_pos: Z) (heap_vertex: Z) (heap_cost: Z)  (PreH1 : (out_i >= n)) (PreH2 : (2 <= n)) (PreH3 : (n < INT_MAX)) (PreH4 : (1 <= m)) (PreH5 : (((2 * m ) + 2 ) < INT_MAX)) (PreH6 : (((4 * m ) + 6 ) < INT_MAX)) (PreH7 : (((2 * m ) + 2 ) <= 100000)) (PreH8 : (src = 0)) (PreH9 : (heap_capacity_2 = ((2 * m ) + 2 ))) (PreH10 : (1 <= out_i)) (PreH11 : (out_i <= n)) (PreH12 : (mst_idx <= (n - 1 ))) (PreH13 : (mst_idx = (out_i - 1 ))) (PreH14 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n)))) (PreH15 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n)))) (PreH16 : forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000)))) (PreH17 : (array_graph n m lf lt lw g )) (PreH18 : (PrimEnv g src )) (PreH19 : (directed_array_graph g l_from_new l_to_new l_weight_new )) (PreH20 : (first_link_matches_vertex_directed_edges g l_from_new l_first l_link )) (PreH21 : (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X )) (PreH22 : (growing_subgraph_state g s )) (PreH23 : (visited_matches_state g s l_visited )) (PreH24 : ((state_vertex_count (s)) = n)) (PreH25 : (selected_edges_match_state g src s l_edge_parent )) (PreH26 : (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 )) (PreH27 : (prim_state_graph_matches rg s )) (PreH28 : (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new )) (PreH29 : forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m ))))) (PreH30 : ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m ))))) (PreH31 : ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X )),
  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.undef_seg out_u mst_idx (n - 1 ) )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.undef_seg out_v mst_idx (n - 1 ) )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.undef_seg out_wt mst_idx (n - 1 ) )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
|--
  “ (out_i >= n) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ (src = 0) ”
  &&  “ (heap_capacity_2 = ((2 * m ) + 2 )) ”
  &&  “ (1 <= out_i) ”
  &&  “ (out_i <= n) ”
  &&  “ (mst_idx <= (n - 1 )) ”
  &&  “ (mst_idx = (out_i - 1 )) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lf) (0))) /\ (((@Znth Z) (a) (lf) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lt) (0))) /\ (((@Znth Z) (a) (lt) (0)) < n))) ”
  &&  “ forall (a : Z), (((0 <= a) /\ (a < m)) -> ((0 <= ((@Znth Z) (a) (lw) (0))) /\ (((@Znth Z) (a) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ (directed_array_graph g l_from_new l_to_new l_weight_new ) ”
  &&  “ (first_link_matches_vertex_directed_edges g l_from_new l_first l_link ) ”
  &&  “ (prim_heap_done_state g src s l_lowcost l_visited l_edge_parent queue_map X ) ”
  &&  “ (growing_subgraph_state g s ) ”
  &&  “ (visited_matches_state g s l_visited ) ”
  &&  “ ((state_vertex_count (s)) = n) ”
  &&  “ (selected_edges_match_state g src s l_edge_parent ) ”
  &&  “ (lowcost_parent_match g s l_lowcost l_edge_parent 1000000000 ) ”
  &&  “ (prim_state_graph_matches rg s ) ”
  &&  “ (prim_result_graph_matches_array_prefix n mst_idx l_out_u l_out_v l_out_wt g rg l_edge_parent l_from_new l_to_new l_weight_new ) ”
  &&  “ forall (v : Z), (((1 <= v) /\ (v < n)) -> ((0 <= ((@Znth Z) (v) (l_edge_parent) (0))) /\ (((@Znth Z) (v) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((out_i < n) -> ((0 <= ((@Znth Z) (out_i) (l_edge_parent) (0))) /\ (((@Znth Z) (out_i) (l_edge_parent) (0)) < (2 * m )))) ”
  &&  “ ((@safeExec St unit) (prim_state_is (s)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.seg out_u 0 mst_idx l_out_u )
  **  (IntArray.seg out_v 0 mst_idx l_out_v )
  **  (IntArray.seg out_wt 0 mst_idx l_out_wt )
  **  (IntArray.full from_new (2 * m ) l_from_new )
  **  (IntArray.full to_new (2 * m ) l_to_new )
  **  (IntArray.full weight_new (2 * m ) l_weight_new )
  **  (IntArray.full first n l_first )
  **  (IntArray.full link (2 * m ) l_link )
  **  (IntArray.full lowcost n l_lowcost )
  **  (IntArray.full visited n l_visited )
  **  (IntArray.full edge_parent n l_edge_parent )
  **  (store_heap heap_cost heap_vertex heap_pos n heap_capacity_2 queue_map heap_size )
.

(* Shallow FunAssertion specs for prim_forward_star_heap. *)
Definition prim_forward_star_heap_sig : FuncSig := ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype.

Definition prim_forward_star_heap_low_level_spec : naive_C_Rules.Spec prim_forward_star_heap_sig :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
ALL (X: (unit -> (St -> Prop))),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  “ ((@safeExec St unit) (initStPred (g) (src)) (Prim2 (g)) X ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )))
  F.

Definition prim_forward_star_heap_high_level_spec : naive_C_Rules.Spec prim_forward_star_heap_sig :=
  fun F =>
ALL (lf: (@list Z)),
ALL (lt: (@list Z)),
ALL (lw: (@list Z)),
ALL (g: G),
ALL (src: Z),
HoareFun ([ * i32;  * i32;  * i32; i32; i32],  * struct "mst_tree")%ctype
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) =>
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )))
  (fun '((_ as from_arr), ((_ as to_arr), ((_ as weight_arr), ((_ as n), (_ as m))))) retval =>
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )))
  F.

Definition prim_forward_star_heap_low_level_spec_entail_high_level_spec :=
forall (lf: (@list Z)) (lt: (@list Z)) (lw: (@list Z)) (g: G) (src: Z) (from_arr: Z) (to_arr: Z) (weight_arr: Z) (n: Z) (m: Z) ,
  (“ (src = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf) (0))) /\ (((@Znth Z) (k) (lf) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt) (0))) /\ (((@Znth Z) (k) (lt) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw) (0))) /\ (((@Znth Z) (k) (lw) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf lt lw g ) ”
  &&  “ (PrimEnv g src ) ”
  &&  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw ))
|--
EX (lf_2: (@list Z)) (lt_2: (@list Z)) (lw_2: (@list Z)) (g_2: G) (src_2: Z) (X: (unit -> (St -> Prop))) ,
  (“ (src_2 = 0) ”
  &&  “ (2 <= n) ”
  &&  “ (n < INT_MAX) ”
  &&  “ (1 <= m) ”
  &&  “ (((2 * m ) + 2 ) < INT_MAX) ”
  &&  “ (((4 * m ) + 6 ) < INT_MAX) ”
  &&  “ (((2 * m ) + 2 ) <= 100000) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lf_2) (0))) /\ (((@Znth Z) (k) (lf_2) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lt_2) (0))) /\ (((@Znth Z) (k) (lt_2) (0)) < n))) ”
  &&  “ forall (k : Z), (((0 <= k) /\ (k < m)) -> ((0 <= ((@Znth Z) (k) (lw_2) (0))) /\ (((@Znth Z) (k) (lw_2) (0)) < 1000000000))) ”
  &&  “ (array_graph n m lf_2 lt_2 lw_2 g_2 ) ”
  &&  “ (PrimEnv g_2 src_2 ) ”
  &&  “ ((@safeExec St unit) (initStPred (g_2) (src_2)) (Prim2 (g_2)) X ) ”
  &&  (IntArray.full from_arr m lf_2 )
  **  (IntArray.full to_arr m lt_2 )
  **  (IntArray.full weight_arr m lw_2 ))
  **
  (ALL (retval: Z),
  (EX (lru_2: (@list Z))  (lrv_2: (@list Z))  (lrwt_2: (@list Z))  (rg_2: G)  (r_from_new_2: Z)  (r_to_new_2: Z)  (r_weight_new_2: Z)  (r_first_2: Z)  (r_link_2: Z)  (r_lowcost_2: Z)  (r_visited_2: Z)  (r_edge_parent_2: Z)  (r_heap_cost_2: Z)  (r_heap_vertex_2: Z)  (r_heap_pos_2: Z)  (r_heap_size_2: Z)  (r_queue_map_2: partial_map)  (l_from_new_ret_2: (@list Z))  (l_to_new_ret_2: (@list Z))  (l_weight_new_ret_2: (@list Z))  (l_first_ret_2: (@list Z))  (l_link_ret_2: (@list Z))  (l_lowcost_ret_2: (@list Z))  (l_visited_ret_2: (@list Z))  (l_edge_parent_ret_2: (@list Z))  (retval_u_2: Z)  (retval_v_2: Z)  (retval_wt_2: Z) ,
  “ ((@safeExec St unit) (prim_state_graph_matches (rg_2)) ((@Monad.ret ( StateRelMonad.M  St) _ unit) (tt)) X ) ”
  &&  “ (prim_result_graph_matches_array n lru_2 lrv_2 lrwt_2 g_2 rg_2 ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u_2)
  **  (IntArray.full retval_u_2 (n - 1 ) lru_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v_2)
  **  (IntArray.full retval_v_2 (n - 1 ) lrv_2 )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt_2)
  **  (IntArray.full retval_wt_2 (n - 1 ) lrwt_2 )
  **  (IntArray.full from_arr m lf_2 )
  **  (IntArray.full to_arr m lt_2 )
  **  (IntArray.full weight_arr m lw_2 )
  **  (IntArray.full r_from_new_2 (2 * m ) l_from_new_ret_2 )
  **  (IntArray.full r_to_new_2 (2 * m ) l_to_new_ret_2 )
  **  (IntArray.full r_weight_new_2 (2 * m ) l_weight_new_ret_2 )
  **  (IntArray.full r_first_2 n l_first_ret_2 )
  **  (IntArray.full r_link_2 (2 * m ) l_link_ret_2 )
  **  (IntArray.full r_lowcost_2 n l_lowcost_ret_2 )
  **  (IntArray.full r_visited_2 n l_visited_ret_2 )
  **  (IntArray.full r_edge_parent_2 n l_edge_parent_ret_2 )
  **  (store_heap r_heap_cost_2 r_heap_vertex_2 r_heap_pos_2 n ((2 * m ) + 2 ) r_queue_map_2 r_heap_size_2 ))
  -*
  (EX (lru: (@list Z))  (lrv: (@list Z))  (lrwt: (@list Z))  (rg: G)  (r_from_new: Z)  (r_to_new: Z)  (r_weight_new: Z)  (r_first: Z)  (r_link: Z)  (r_lowcost: Z)  (r_visited: Z)  (r_edge_parent: Z)  (r_heap_cost: Z)  (r_heap_vertex: Z)  (r_heap_pos: Z)  (r_heap_size: Z)  (r_queue_map: partial_map)  (l_from_new_ret: (@list Z))  (l_to_new_ret: (@list Z))  (l_weight_new_ret: (@list Z))  (l_first_ret: (@list Z))  (l_link_ret: (@list Z))  (l_lowcost_ret: (@list Z))  (l_visited_ret: (@list Z))  (l_edge_parent_ret: (@list Z))  (retval_u: Z)  (retval_v: Z)  (retval_wt: Z) ,
  “ (return_is_mst g rg ) ”
  &&  “ (prim_result_graph_matches_array n lru lrv lrwt g rg ) ”
  &&  “ (retval <> 0) ”
  &&  ((&((retval)  # "mst_tree" ->ₛ "u")) # Ptr  |-> retval_u)
  **  (IntArray.full retval_u (n - 1 ) lru )
  **  ((&((retval)  # "mst_tree" ->ₛ "v")) # Ptr  |-> retval_v)
  **  (IntArray.full retval_v (n - 1 ) lrv )
  **  ((&((retval)  # "mst_tree" ->ₛ "wt")) # Ptr  |-> retval_wt)
  **  (IntArray.full retval_wt (n - 1 ) lrwt )
  **  (IntArray.full from_arr m lf )
  **  (IntArray.full to_arr m lt )
  **  (IntArray.full weight_arr m lw )
  **  (IntArray.full r_from_new (2 * m ) l_from_new_ret )
  **  (IntArray.full r_to_new (2 * m ) l_to_new_ret )
  **  (IntArray.full r_weight_new (2 * m ) l_weight_new_ret )
  **  (IntArray.full r_first n l_first_ret )
  **  (IntArray.full r_link (2 * m ) l_link_ret )
  **  (IntArray.full r_lowcost n l_lowcost_ret )
  **  (IntArray.full r_visited n l_visited_ret )
  **  (IntArray.full r_edge_parent n l_edge_parent_ret )
  **  (store_heap r_heap_cost r_heap_vertex r_heap_pos n ((2 * m ) + 2 ) r_queue_map r_heap_size )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.

Axiom proof_of_prim_forward_star_heap_safety_wit_1 : prim_forward_star_heap_safety_wit_1.
Axiom proof_of_prim_forward_star_heap_safety_wit_2 : prim_forward_star_heap_safety_wit_2.
Axiom proof_of_prim_forward_star_heap_safety_wit_3 : prim_forward_star_heap_safety_wit_3.
Axiom proof_of_prim_forward_star_heap_safety_wit_4 : prim_forward_star_heap_safety_wit_4.
Axiom proof_of_prim_forward_star_heap_safety_wit_5 : prim_forward_star_heap_safety_wit_5.
Axiom proof_of_prim_forward_star_heap_safety_wit_6 : prim_forward_star_heap_safety_wit_6.
Axiom proof_of_prim_forward_star_heap_safety_wit_7 : prim_forward_star_heap_safety_wit_7.
Axiom proof_of_prim_forward_star_heap_safety_wit_8 : prim_forward_star_heap_safety_wit_8.
Axiom proof_of_prim_forward_star_heap_safety_wit_9 : prim_forward_star_heap_safety_wit_9.
Axiom proof_of_prim_forward_star_heap_safety_wit_10 : prim_forward_star_heap_safety_wit_10.
Axiom proof_of_prim_forward_star_heap_safety_wit_11 : prim_forward_star_heap_safety_wit_11.
Axiom proof_of_prim_forward_star_heap_safety_wit_12 : prim_forward_star_heap_safety_wit_12.
Axiom proof_of_prim_forward_star_heap_safety_wit_13 : prim_forward_star_heap_safety_wit_13.
Axiom proof_of_prim_forward_star_heap_safety_wit_14 : prim_forward_star_heap_safety_wit_14.
Axiom proof_of_prim_forward_star_heap_safety_wit_15 : prim_forward_star_heap_safety_wit_15.
Axiom proof_of_prim_forward_star_heap_safety_wit_16 : prim_forward_star_heap_safety_wit_16.
Axiom proof_of_prim_forward_star_heap_safety_wit_17 : prim_forward_star_heap_safety_wit_17.
Axiom proof_of_prim_forward_star_heap_safety_wit_18 : prim_forward_star_heap_safety_wit_18.
Axiom proof_of_prim_forward_star_heap_safety_wit_19 : prim_forward_star_heap_safety_wit_19.
Axiom proof_of_prim_forward_star_heap_safety_wit_20 : prim_forward_star_heap_safety_wit_20.
Axiom proof_of_prim_forward_star_heap_safety_wit_21 : prim_forward_star_heap_safety_wit_21.
Axiom proof_of_prim_forward_star_heap_safety_wit_22 : prim_forward_star_heap_safety_wit_22.
Axiom proof_of_prim_forward_star_heap_safety_wit_23 : prim_forward_star_heap_safety_wit_23.
Axiom proof_of_prim_forward_star_heap_safety_wit_24 : prim_forward_star_heap_safety_wit_24.
Axiom proof_of_prim_forward_star_heap_safety_wit_25 : prim_forward_star_heap_safety_wit_25.
Axiom proof_of_prim_forward_star_heap_safety_wit_26 : prim_forward_star_heap_safety_wit_26.
Axiom proof_of_prim_forward_star_heap_safety_wit_27 : prim_forward_star_heap_safety_wit_27.
Axiom proof_of_prim_forward_star_heap_safety_wit_28 : prim_forward_star_heap_safety_wit_28.
Axiom proof_of_prim_forward_star_heap_safety_wit_29 : prim_forward_star_heap_safety_wit_29.
Axiom proof_of_prim_forward_star_heap_safety_wit_30 : prim_forward_star_heap_safety_wit_30.
Axiom proof_of_prim_forward_star_heap_safety_wit_31 : prim_forward_star_heap_safety_wit_31.
Axiom proof_of_prim_forward_star_heap_safety_wit_32 : prim_forward_star_heap_safety_wit_32.
Axiom proof_of_prim_forward_star_heap_safety_wit_33 : prim_forward_star_heap_safety_wit_33.
Axiom proof_of_prim_forward_star_heap_safety_wit_34 : prim_forward_star_heap_safety_wit_34.
Axiom proof_of_prim_forward_star_heap_safety_wit_35 : prim_forward_star_heap_safety_wit_35.
Axiom proof_of_prim_forward_star_heap_safety_wit_36 : prim_forward_star_heap_safety_wit_36.
Axiom proof_of_prim_forward_star_heap_safety_wit_37 : prim_forward_star_heap_safety_wit_37.
Axiom proof_of_prim_forward_star_heap_safety_wit_38 : prim_forward_star_heap_safety_wit_38.
Axiom proof_of_prim_forward_star_heap_safety_wit_39 : prim_forward_star_heap_safety_wit_39.
Axiom proof_of_prim_forward_star_heap_safety_wit_40 : prim_forward_star_heap_safety_wit_40.
Axiom proof_of_prim_forward_star_heap_safety_wit_41 : prim_forward_star_heap_safety_wit_41.
Axiom proof_of_prim_forward_star_heap_safety_wit_42 : prim_forward_star_heap_safety_wit_42.
Axiom proof_of_prim_forward_star_heap_safety_wit_43 : prim_forward_star_heap_safety_wit_43.
Axiom proof_of_prim_forward_star_heap_safety_wit_44 : prim_forward_star_heap_safety_wit_44.
Axiom proof_of_prim_forward_star_heap_safety_wit_45 : prim_forward_star_heap_safety_wit_45.
Axiom proof_of_prim_forward_star_heap_safety_wit_46 : prim_forward_star_heap_safety_wit_46.
Axiom proof_of_prim_forward_star_heap_safety_wit_47 : prim_forward_star_heap_safety_wit_47.
Axiom proof_of_prim_forward_star_heap_safety_wit_48 : prim_forward_star_heap_safety_wit_48.
Axiom proof_of_prim_forward_star_heap_safety_wit_49 : prim_forward_star_heap_safety_wit_49.
Axiom proof_of_prim_forward_star_heap_safety_wit_50 : prim_forward_star_heap_safety_wit_50.
Axiom proof_of_prim_forward_star_heap_safety_wit_51 : prim_forward_star_heap_safety_wit_51.
Axiom proof_of_prim_forward_star_heap_safety_wit_52 : prim_forward_star_heap_safety_wit_52.
Axiom proof_of_prim_forward_star_heap_safety_wit_53 : prim_forward_star_heap_safety_wit_53.
Axiom proof_of_prim_forward_star_heap_safety_wit_54 : prim_forward_star_heap_safety_wit_54.
Axiom proof_of_prim_forward_star_heap_safety_wit_55 : prim_forward_star_heap_safety_wit_55.
Axiom proof_of_prim_forward_star_heap_safety_wit_56 : prim_forward_star_heap_safety_wit_56.
Axiom proof_of_prim_forward_star_heap_safety_wit_57 : prim_forward_star_heap_safety_wit_57.
Axiom proof_of_prim_forward_star_heap_safety_wit_58 : prim_forward_star_heap_safety_wit_58.
Axiom proof_of_prim_forward_star_heap_safety_wit_59 : prim_forward_star_heap_safety_wit_59.
Axiom proof_of_prim_forward_star_heap_safety_wit_60 : prim_forward_star_heap_safety_wit_60.
Axiom proof_of_prim_forward_star_heap_safety_wit_61 : prim_forward_star_heap_safety_wit_61.
Axiom proof_of_prim_forward_star_heap_safety_wit_62 : prim_forward_star_heap_safety_wit_62.
Axiom proof_of_prim_forward_star_heap_safety_wit_63 : prim_forward_star_heap_safety_wit_63.
Axiom proof_of_prim_forward_star_heap_safety_wit_64 : prim_forward_star_heap_safety_wit_64.
Axiom proof_of_prim_forward_star_heap_safety_wit_65 : prim_forward_star_heap_safety_wit_65.
Axiom proof_of_prim_forward_star_heap_safety_wit_66 : prim_forward_star_heap_safety_wit_66.
Axiom proof_of_prim_forward_star_heap_safety_wit_67 : prim_forward_star_heap_safety_wit_67.
Axiom proof_of_prim_forward_star_heap_safety_wit_68 : prim_forward_star_heap_safety_wit_68.
Axiom proof_of_prim_forward_star_heap_safety_wit_69 : prim_forward_star_heap_safety_wit_69.
Axiom proof_of_prim_forward_star_heap_safety_wit_70 : prim_forward_star_heap_safety_wit_70.
Axiom proof_of_prim_forward_star_heap_safety_wit_71 : prim_forward_star_heap_safety_wit_71.
Axiom proof_of_prim_forward_star_heap_safety_wit_72 : prim_forward_star_heap_safety_wit_72.
Axiom proof_of_prim_forward_star_heap_safety_wit_73 : prim_forward_star_heap_safety_wit_73.
Axiom proof_of_prim_forward_star_heap_safety_wit_74 : prim_forward_star_heap_safety_wit_74.
Axiom proof_of_prim_forward_star_heap_safety_wit_75 : prim_forward_star_heap_safety_wit_75.
Axiom proof_of_prim_forward_star_heap_safety_wit_76 : prim_forward_star_heap_safety_wit_76.
Axiom proof_of_prim_forward_star_heap_safety_wit_77 : prim_forward_star_heap_safety_wit_77.
Axiom proof_of_prim_forward_star_heap_safety_wit_78 : prim_forward_star_heap_safety_wit_78.
Axiom proof_of_prim_forward_star_heap_safety_wit_79 : prim_forward_star_heap_safety_wit_79.
Axiom proof_of_prim_forward_star_heap_safety_wit_80 : prim_forward_star_heap_safety_wit_80.
Axiom proof_of_prim_forward_star_heap_safety_wit_81 : prim_forward_star_heap_safety_wit_81.
Axiom proof_of_prim_forward_star_heap_safety_wit_82 : prim_forward_star_heap_safety_wit_82.
Axiom proof_of_prim_forward_star_heap_safety_wit_83 : prim_forward_star_heap_safety_wit_83.
Axiom proof_of_prim_forward_star_heap_safety_wit_84 : prim_forward_star_heap_safety_wit_84.
Axiom proof_of_prim_forward_star_heap_safety_wit_85 : prim_forward_star_heap_safety_wit_85.
Axiom proof_of_prim_forward_star_heap_safety_wit_86 : prim_forward_star_heap_safety_wit_86.
Axiom proof_of_prim_forward_star_heap_safety_wit_87 : prim_forward_star_heap_safety_wit_87.
Axiom proof_of_prim_forward_star_heap_safety_wit_88 : prim_forward_star_heap_safety_wit_88.
Axiom proof_of_prim_forward_star_heap_safety_wit_89 : prim_forward_star_heap_safety_wit_89.
Axiom proof_of_prim_forward_star_heap_safety_wit_90 : prim_forward_star_heap_safety_wit_90.
Axiom proof_of_prim_forward_star_heap_safety_wit_91 : prim_forward_star_heap_safety_wit_91.
Axiom proof_of_prim_forward_star_heap_safety_wit_92 : prim_forward_star_heap_safety_wit_92.
Axiom proof_of_prim_forward_star_heap_safety_wit_93 : prim_forward_star_heap_safety_wit_93.
Axiom proof_of_prim_forward_star_heap_safety_wit_94 : prim_forward_star_heap_safety_wit_94.
Axiom proof_of_prim_forward_star_heap_safety_wit_95 : prim_forward_star_heap_safety_wit_95.
Axiom proof_of_prim_forward_star_heap_safety_wit_96 : prim_forward_star_heap_safety_wit_96.
Axiom proof_of_prim_forward_star_heap_safety_wit_97 : prim_forward_star_heap_safety_wit_97.
Axiom proof_of_prim_forward_star_heap_safety_wit_98 : prim_forward_star_heap_safety_wit_98.
Axiom proof_of_prim_forward_star_heap_safety_wit_99 : prim_forward_star_heap_safety_wit_99.
Axiom proof_of_prim_forward_star_heap_safety_wit_100 : prim_forward_star_heap_safety_wit_100.
Axiom proof_of_prim_forward_star_heap_safety_wit_101 : prim_forward_star_heap_safety_wit_101.
Axiom proof_of_prim_forward_star_heap_safety_wit_102 : prim_forward_star_heap_safety_wit_102.
Axiom proof_of_prim_forward_star_heap_safety_wit_103 : prim_forward_star_heap_safety_wit_103.
Axiom proof_of_prim_forward_star_heap_safety_wit_104 : prim_forward_star_heap_safety_wit_104.
Axiom proof_of_prim_forward_star_heap_safety_wit_105 : prim_forward_star_heap_safety_wit_105.
Axiom proof_of_prim_forward_star_heap_safety_wit_106 : prim_forward_star_heap_safety_wit_106.
Axiom proof_of_prim_forward_star_heap_safety_wit_107 : prim_forward_star_heap_safety_wit_107.
Axiom proof_of_prim_forward_star_heap_safety_wit_108 : prim_forward_star_heap_safety_wit_108.
Axiom proof_of_prim_forward_star_heap_entail_wit_1 : prim_forward_star_heap_entail_wit_1.
Axiom proof_of_prim_forward_star_heap_entail_wit_2 : prim_forward_star_heap_entail_wit_2.
Axiom proof_of_prim_forward_star_heap_entail_wit_3 : prim_forward_star_heap_entail_wit_3.
Axiom proof_of_prim_forward_star_heap_entail_wit_4 : prim_forward_star_heap_entail_wit_4.
Axiom proof_of_prim_forward_star_heap_entail_wit_5 : prim_forward_star_heap_entail_wit_5.
Axiom proof_of_prim_forward_star_heap_entail_wit_6 : prim_forward_star_heap_entail_wit_6.
Axiom proof_of_prim_forward_star_heap_entail_wit_7 : prim_forward_star_heap_entail_wit_7.
Axiom proof_of_prim_forward_star_heap_entail_wit_8 : prim_forward_star_heap_entail_wit_8.
Axiom proof_of_prim_forward_star_heap_entail_wit_9 : prim_forward_star_heap_entail_wit_9.
Axiom proof_of_prim_forward_star_heap_entail_wit_10 : prim_forward_star_heap_entail_wit_10.
Axiom proof_of_prim_forward_star_heap_entail_wit_11 : prim_forward_star_heap_entail_wit_11.
Axiom proof_of_prim_forward_star_heap_entail_wit_12 : prim_forward_star_heap_entail_wit_12.
Axiom proof_of_prim_forward_star_heap_entail_wit_13 : prim_forward_star_heap_entail_wit_13.
Axiom proof_of_prim_forward_star_heap_entail_wit_14 : prim_forward_star_heap_entail_wit_14.
Axiom proof_of_prim_forward_star_heap_entail_wit_15 : prim_forward_star_heap_entail_wit_15.
Axiom proof_of_prim_forward_star_heap_entail_wit_16 : prim_forward_star_heap_entail_wit_16.
Axiom proof_of_prim_forward_star_heap_entail_wit_17 : prim_forward_star_heap_entail_wit_17.
Axiom proof_of_prim_forward_star_heap_entail_wit_18 : prim_forward_star_heap_entail_wit_18.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_1 : prim_forward_star_heap_entail_wit_19_1.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_2 : prim_forward_star_heap_entail_wit_19_2.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_3 : prim_forward_star_heap_entail_wit_19_3.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_4 : prim_forward_star_heap_entail_wit_19_4.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_5 : prim_forward_star_heap_entail_wit_19_5.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_6 : prim_forward_star_heap_entail_wit_19_6.
Axiom proof_of_prim_forward_star_heap_entail_wit_19_7 : prim_forward_star_heap_entail_wit_19_7.
Axiom proof_of_prim_forward_star_heap_entail_wit_20 : prim_forward_star_heap_entail_wit_20.
Axiom proof_of_prim_forward_star_heap_entail_wit_21_1 : prim_forward_star_heap_entail_wit_21_1.
Axiom proof_of_prim_forward_star_heap_entail_wit_21_2 : prim_forward_star_heap_entail_wit_21_2.
Axiom proof_of_prim_forward_star_heap_entail_wit_22 : prim_forward_star_heap_entail_wit_22.
Axiom proof_of_prim_forward_star_heap_entail_wit_23 : prim_forward_star_heap_entail_wit_23.
Axiom proof_of_prim_forward_star_heap_return_wit_1 : prim_forward_star_heap_return_wit_1.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_1 : prim_forward_star_heap_partial_solve_wit_1.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_2 : prim_forward_star_heap_partial_solve_wit_2.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_3 : prim_forward_star_heap_partial_solve_wit_3.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_4 : prim_forward_star_heap_partial_solve_wit_4.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_5 : prim_forward_star_heap_partial_solve_wit_5.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_6 : prim_forward_star_heap_partial_solve_wit_6.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_7 : prim_forward_star_heap_partial_solve_wit_7.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_8 : prim_forward_star_heap_partial_solve_wit_8.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_9 : prim_forward_star_heap_partial_solve_wit_9.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_10 : prim_forward_star_heap_partial_solve_wit_10.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_11 : prim_forward_star_heap_partial_solve_wit_11.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_12 : prim_forward_star_heap_partial_solve_wit_12.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_13 : prim_forward_star_heap_partial_solve_wit_13.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_14 : prim_forward_star_heap_partial_solve_wit_14.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_15 : prim_forward_star_heap_partial_solve_wit_15.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_16 : prim_forward_star_heap_partial_solve_wit_16.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_17 : prim_forward_star_heap_partial_solve_wit_17.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_18 : prim_forward_star_heap_partial_solve_wit_18.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_19 : prim_forward_star_heap_partial_solve_wit_19.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_20 : prim_forward_star_heap_partial_solve_wit_20.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_21 : prim_forward_star_heap_partial_solve_wit_21.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_22 : prim_forward_star_heap_partial_solve_wit_22.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_23 : prim_forward_star_heap_partial_solve_wit_23.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_24 : prim_forward_star_heap_partial_solve_wit_24.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_25 : prim_forward_star_heap_partial_solve_wit_25.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_26 : prim_forward_star_heap_partial_solve_wit_26.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_27 : prim_forward_star_heap_partial_solve_wit_27.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_28 : prim_forward_star_heap_partial_solve_wit_28.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_29 : prim_forward_star_heap_partial_solve_wit_29.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_30 : prim_forward_star_heap_partial_solve_wit_30.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_31 : prim_forward_star_heap_partial_solve_wit_31.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_32 : prim_forward_star_heap_partial_solve_wit_32.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_33 : prim_forward_star_heap_partial_solve_wit_33.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_34 : prim_forward_star_heap_partial_solve_wit_34.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_35 : prim_forward_star_heap_partial_solve_wit_35.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_36 : prim_forward_star_heap_partial_solve_wit_36.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_37 : prim_forward_star_heap_partial_solve_wit_37.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_38_pure : prim_forward_star_heap_partial_solve_wit_38_pure.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_38 : prim_forward_star_heap_partial_solve_wit_38.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_39_pure : prim_forward_star_heap_partial_solve_wit_39_pure.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_39 : prim_forward_star_heap_partial_solve_wit_39.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_40 : prim_forward_star_heap_partial_solve_wit_40.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_41 : prim_forward_star_heap_partial_solve_wit_41.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_42 : prim_forward_star_heap_partial_solve_wit_42.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_43 : prim_forward_star_heap_partial_solve_wit_43.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_44 : prim_forward_star_heap_partial_solve_wit_44.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_45 : prim_forward_star_heap_partial_solve_wit_45.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_46_pure : prim_forward_star_heap_partial_solve_wit_46_pure.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_46 : prim_forward_star_heap_partial_solve_wit_46.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_47 : prim_forward_star_heap_partial_solve_wit_47.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_48 : prim_forward_star_heap_partial_solve_wit_48.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_49 : prim_forward_star_heap_partial_solve_wit_49.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_50 : prim_forward_star_heap_partial_solve_wit_50.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_51 : prim_forward_star_heap_partial_solve_wit_51.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_52 : prim_forward_star_heap_partial_solve_wit_52.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_53 : prim_forward_star_heap_partial_solve_wit_53.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_54 : prim_forward_star_heap_partial_solve_wit_54.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_55 : prim_forward_star_heap_partial_solve_wit_55.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_56 : prim_forward_star_heap_partial_solve_wit_56.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_57 : prim_forward_star_heap_partial_solve_wit_57.
Axiom proof_of_prim_forward_star_heap_partial_solve_wit_58 : prim_forward_star_heap_partial_solve_wit_58.
Axiom proof_of_prim_forward_star_heap_low_level_spec_entail_high_level_spec : prim_forward_star_heap_low_level_spec_entail_high_level_spec.

End VC_Correct.
