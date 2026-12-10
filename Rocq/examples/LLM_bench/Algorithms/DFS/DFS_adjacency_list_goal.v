From SimpleC.Verification Require Import VCPrelude.
Import naive_C_Rules.
From SimpleC.Verification Require Import SafeExecPrelude.
Require Import SimpleC.EE.QCP_demos_LLM.sll_lib.
Require Import Algorithms.DFS.DFS.
Require Import SimpleC.EE.LLM_bench.Algorithms.DFS.DFS_adjacency_list_lib.
Import ZSimpleGraph.
Local Open Scope sac.
From SimpleC.Verification Require Import safeexec_strategy_goal.
From SimpleC.Verification Require Import safeexec_strategy_proof.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_goal.
From SimpleC.EE.QCP_demos_LLM Require Import sll_strategy_proof.

Module Specs.
Module dfs_adjacency_list.
Definition low_level_spec : naive_C_Rules.Spec ([ *  * struct "list"; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (row_ptrs: (@list Z)),
ALL (node_addrs: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (X: (unit -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * struct "list"; i32;  * i32; i32], void)%ctype
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set )))
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g low_visited_set )))
  F.
Definition bind_spec : naive_C_Rules.Spec ([ *  * struct "list"; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL B : Type,
ALL (g: G),
ALL (row_ptrs: (@list Z)),
ALL (node_addrs: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))),
ALL (X: (B -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * struct "list"; i32;  * i32; i32], void)%ctype
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyList.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set )))
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g bind_visited_set )))
  F.
Definition high_level_spec : naive_C_Rules.Spec ([ *  * struct "list"; i32;  * i32; i32], void)%ctype :=
  fun F =>
ALL (g: G),
ALL (initial_visited_set: (Z -> Prop)),
HoareFun ([ *  * struct "list"; i32;  * i32; i32], void)%ctype
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyList.empty_visited initial_visited_set ) ”
  &&  (DFSAdjacencyList.graph adjacency g )
  **  (DFSAdjacencyList.visited visited_2 g initial_visited_set )))
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (high_visited_set: (Z -> Prop)) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyList.is_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyList.is_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (DFSAdjacencyList.graph adjacency g )
  **  (DFSAdjacencyList.visited visited_2 g high_visited_set )))
  F.
End dfs_adjacency_list.
End Specs.

Module FnPtrSpec.
Module dfs_adjacency_list.
Definition low_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_list" ) ) Specs.dfs_adjacency_list.low_level_spec.
Definition bind_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_list" ) ) Specs.dfs_adjacency_list.bind_spec.
Definition high_level_spec : Assertion :=
  func_ptr_spec ( &( "dfs_adjacency_list" ) ) Specs.dfs_adjacency_list.high_level_spec.
End dfs_adjacency_list.
End FnPtrSpec.

(*----- Function dfs_adjacency_list -----*)

Definition dfs_adjacency_list_safety_wit_1 :=
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  ((( &( "adjacency" ) )) # Ptr  |-> adjacency)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
|--
  “ (1 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 1) ”
.

Definition dfs_adjacency_list_safety_wit_2 :=
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (loop_set: (Z -> Prop)) (loop_values: (@list Z)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (todo_addrs: (@list Z)) (done: (@list Z)) (todo: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH8 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH9 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH10 : (row_node_addrs = ((@app Z) (done_addrs) (todo_addrs)))) (PreH11 : (row = ((@app Z) (done) (todo)))) (PreH12 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH13 : (DFSAdjacencyList.visited_extension visited_set loop_set )) (PreH14 : (loop_set vertex )) (PreH15 : (DFSAdjacencyList.all_visited done loop_set )) (PreH16 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH17 : (ZSimpleGraph.visited_values g loop_values loop_set )),
  ((( &( "adjacency" ) )) # Ptr  |-> adjacency)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "edge" ) )) # Ptr  |-> edge_value)
  **  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo )
  **  (IntArray.full visited_2 vertex_count_2 loop_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_list_safety_wit_3 :=
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (read_set: (Z -> Prop)) (read_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set read_set )) (PreH18 : (read_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited done read_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH21 : (ZSimpleGraph.visited_values g read_values read_set )),
  ((( &( "adjacency" ) )) # Ptr  |-> adjacency)
  **  ((( &( "vertex_count" ) )) # Int  |-> vertex_count_2)
  **  ((( &( "visited" ) )) # Ptr  |-> visited_2)
  **  ((( &( "vertex" ) )) # Int  |-> vertex)
  **  ((( &( "neighbor" ) )) # Int  |-> neighbor)
  **  ((( &( "edge" ) )) # Ptr  |-> edge_value)
  **  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) (read_values) (0)))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 read_values )
|--
  “ (0 <= INT_MAX) ”
  &&  “ ((INT_MIN) <= 0) ”
.

Definition dfs_adjacency_list_entail_wit_1 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set )
|--
  EX (values: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set )
|--
  EX (values: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
).

Definition dfs_adjacency_list_entail_wit_2 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  (IntArray.full visited_2 vertex_count_2 ((@replace_Znth Z) (vertex) (1) (values)) )
  **  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
|--
  EX (split_set: (Z -> Prop))  (split_values: (@list Z))  (row_head: Z)  (row: (@list Z))  (row_node_addrs: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set split_set ) ”
  &&  “ (split_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g split_values split_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sll row_head row_node_addrs row )
  **  (IntArray.full visited_2 vertex_count_2 split_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
|--
  EX (split_set: (Z -> Prop)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set split_set ) ”
  &&  “ (split_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g ((@replace_Znth Z) (vertex) (1) (values)) split_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> ((@Znth Z) (vertex) (row_ptrs) (0)))
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sll ((@Znth Z) (vertex) (row_ptrs) (0)) ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) )
).

Definition dfs_adjacency_list_entail_wit_3 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (split_set: (Z -> Prop)) (split_values: (@list Z)) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH8 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH9 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH10 : (DFSAdjacencyList.visited_extension visited_set split_set )) (PreH11 : (split_set vertex )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g split_values split_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sll row_head row_node_addrs row )
  **  (IntArray.full visited_2 vertex_count_2 split_values )
|--
  EX (loop_set: (Z -> Prop))  (loop_values: (@list Z))  (row_head_2: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs: (@list Z))  (todo_addrs: (@list Z))  (done: (@list Z))  (todo: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs) (todo_addrs))) ”
  &&  “ (row_2 = ((@app Z) (done) (todo))) ”
  &&  “ (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set loop_set ) ”
  &&  “ (loop_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done loop_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g loop_values loop_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 row_head done_addrs done )
  **  (DFSAdjacencyList.addressed_sll row_head todo_addrs todo )
  **  (IntArray.full visited_2 vertex_count_2 loop_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (vertex: Z) (split_set: (Z -> Prop)) (split_values: (@list Z)) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH8 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH9 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH10 : (DFSAdjacencyList.visited_extension visited_set split_set )) (PreH11 : (split_set vertex )) (PreH12 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (split_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH13 : (ZSimpleGraph.visited_values g split_values split_set )),
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sll row_head row_node_addrs row )
|--
  EX (loop_set: (Z -> Prop))  (done_addrs: (@list Z))  (todo_addrs: (@list Z))  (done: (@list Z))  (todo: (@list Z)) ,
  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs) (todo_addrs))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done) (todo))) ”
  &&  “ (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set loop_set ) ”
  &&  “ (loop_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done loop_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g split_values loop_set ) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) row_head done_addrs done )
  **  (DFSAdjacencyList.addressed_sll row_head todo_addrs todo )
).

Definition dfs_adjacency_list_entail_wit_4 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (loop_set: (Z -> Prop)) (loop_values: (@list Z)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (todo_addrs: (@list Z)) (done: (@list Z)) (todo: (@list Z))  (PreH1 : (edge_value <> 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH9 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH10 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH11 : (row_node_addrs = ((@app Z) (done_addrs) (todo_addrs)))) (PreH12 : (row = ((@app Z) (done) (todo)))) (PreH13 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set )) (PreH15 : (loop_set vertex )) (PreH16 : (DFSAdjacencyList.all_visited done loop_set )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo )
  **  (IntArray.full visited_2 vertex_count_2 loop_values )
|--
  EX (cursor_set: (Z -> Prop))  (cursor_values: (@list Z))  (row_head_2: Z)  (next: Z)  (datum: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs: (@list Z))  (done_2: (@list Z))  (rest: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g datum ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= datum) ”
  &&  “ (datum < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs))))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (((@cons Z) (datum) (rest))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set cursor_set ) ”
  &&  “ (cursor_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 cursor_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g cursor_values cursor_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> datum)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (IntArray.full visited_2 vertex_count_2 cursor_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (vertex: Z) (loop_set: (Z -> Prop)) (loop_values: (@list Z)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (todo_addrs: (@list Z)) (done: (@list Z)) (todo: (@list Z))  (PreH1 : (edge_value <> 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH9 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH10 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH11 : (row_node_addrs = ((@app Z) (done_addrs) (todo_addrs)))) (PreH12 : (row = ((@app Z) (done) (todo)))) (PreH13 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set )) (PreH15 : (loop_set vertex )) (PreH16 : (DFSAdjacencyList.all_visited done loop_set )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set )),
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo )
|--
  EX (cursor_set: (Z -> Prop))  (next: Z)  (datum: Z)  (done_addrs_2: (@list Z))  (rest_addrs: (@list Z))  (done_2: (@list Z))  (rest: (@list Z)) ,
  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g datum ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= datum) ”
  &&  “ (datum < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs))))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (((@cons Z) (datum) (rest))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set cursor_set ) ”
  &&  “ (cursor_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 cursor_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g loop_values cursor_set ) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> datum)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
).

Definition dfs_adjacency_list_entail_wit_5 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (cursor_set: (Z -> Prop)) (cursor_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (datum: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g datum )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= datum)) (PreH9 : (datum < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (datum) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set cursor_set )) (PreH18 : (cursor_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited done cursor_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH21 : (ZSimpleGraph.visited_values g cursor_values cursor_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> datum)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (IntArray.full visited_2 vertex_count_2 cursor_values )
|--
  EX (read_set: (Z -> Prop))  (read_values: (@list Z))  (row_head_2: Z)  (next_2: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g datum ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= datum) ”
  &&  “ (datum < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (((@cons Z) (datum) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set read_set ) ”
  &&  “ (read_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 read_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g read_values read_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> datum)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next_2)
  **  (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2 )
  **  (((visited_2 + (datum * sizeof(INT)))) # Int  |-> ((@Znth Z) (datum) (read_values) (0)))
  **  (IntArray.missing_i visited_2 datum 0 vertex_count_2 read_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (cursor_set: (Z -> Prop)) (cursor_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (datum: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g datum )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= datum)) (PreH9 : (datum < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (datum) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set cursor_set )) (PreH18 : (cursor_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited done cursor_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (cursor_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH21 : (ZSimpleGraph.visited_values g cursor_values cursor_set )),
  (IntArray.missing_i visited_2 datum 0 vertex_count_2 cursor_values )
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
|--
  EX (read_set: (Z -> Prop))  (read_values: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (((@Znth Z) (datum) (read_values) (0)) = (Znth datum cursor_values 0)) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g datum ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= datum) ”
  &&  “ (datum < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (((@cons Z) (datum) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set read_set ) ”
  &&  “ (read_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 read_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g read_values read_set ) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) edge_value done_addrs_2 done_2 )
  **  (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2 )
  **  (IntArray.missing_i visited_2 datum 0 vertex_count_2 read_values )
).

Definition dfs_adjacency_list_entail_wit_6 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (read_set: (Z -> Prop)) (read_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (((@Znth Z) (neighbor) (read_values) (0)) = 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex )) (PreH6 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_value <> 0)) (PreH12 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH13 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH14 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH15 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH16 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH17 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH18 : (DFSAdjacencyList.visited_extension visited_set read_set )) (PreH19 : (read_set vertex )) (PreH20 : (DFSAdjacencyList.all_visited done read_set )) (PreH21 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH22 : (ZSimpleGraph.visited_values g read_values read_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) (read_values) (0)))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 read_values )
|--
  EX (call_set: (Z -> Prop))  (row_head_2: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set call_set ) ”
  &&  “ (call_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 call_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g call_set )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (read_set: (Z -> Prop)) (read_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (((@Znth Z) (neighbor) (read_values) (0)) <= INT_MAX)) (PreH2 : (neighbor <= INT_MAX)) (PreH3 : (((@Znth Z) (neighbor) (read_values) (0)) >= INT_MIN)) (PreH4 : (neighbor >= INT_MIN)) (PreH5 : (((@Znth Z) (neighbor) (read_values) (0)) = 0)) (PreH6 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH7 : (0 < vertex_count_2)) (PreH8 : (vertex_count_2 < INT_MAX)) (PreH9 : (ZSimpleGraph.vertex_valid g vertex )) (PreH10 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH11 : (0 <= vertex)) (PreH12 : (vertex < vertex_count_2)) (PreH13 : (0 <= neighbor)) (PreH14 : (neighbor < vertex_count_2)) (PreH15 : (edge_value <> 0)) (PreH16 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH17 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH18 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH19 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH20 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH21 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH22 : (DFSAdjacencyList.visited_extension visited_set read_set )) (PreH23 : (read_set vertex )) (PreH24 : (DFSAdjacencyList.all_visited done read_set )) (PreH25 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH26 : (ZSimpleGraph.visited_values g read_values read_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) (read_values) (0)))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 read_values )
|--
  EX (call_set: (Z -> Prop))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set call_set ) ”
  &&  “ (call_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 call_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g call_set )
).

Definition dfs_adjacency_list_entail_wit_7 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_set: (Z -> Prop)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z) (bind_visited_set: (Z -> Prop))  (PreH1 : (DFSAdjacencyList.visited_extension call_set bind_visited_set )) (PreH2 : (bind_visited_set neighbor )) (PreH3 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) unit)) ((DFSAdjacencyList.dfs_continue (g) (vertex))) (tt)) X )) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : (0 <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value <> 0)) (PreH14 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH15 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH16 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH17 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH18 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH19 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set call_set )) (PreH21 : (call_set vertex )) (PreH22 : (DFSAdjacencyList.all_visited done call_set )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g bind_visited_set )
|--
  EX (after_set: (Z -> Prop))  (after_values: (@list Z))  (row_head_2: Z)  (next: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set after_set ) ”
  &&  “ (after_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited ((@app Z) (done_2) (((@cons Z) (neighbor) ((@nil Z))))) after_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g after_values after_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2 )
  **  (IntArray.full visited_2 vertex_count_2 after_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_set: (Z -> Prop)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z) (bind_visited_set: (Z -> Prop))  (PreH1 : (DFSAdjacencyList.visited_extension call_set bind_visited_set )) (PreH2 : (bind_visited_set neighbor )) (PreH3 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) unit)) ((DFSAdjacencyList.dfs_continue (g) (vertex))) (tt)) X )) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : (0 <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value <> 0)) (PreH14 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH15 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH16 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH17 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH18 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH19 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set call_set )) (PreH21 : (call_set vertex )) (PreH22 : (DFSAdjacencyList.all_visited done call_set )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g bind_visited_set )
|--
  EX (after_set: (Z -> Prop))  (after_values: (@list Z))  (next: Z)  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set after_set ) ”
  &&  “ (after_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited ((@app Z) (done_2) (((@cons Z) (neighbor) ((@nil Z))))) after_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g after_values after_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> ((@Znth Z) (vertex) (row_ptrs) (0)))
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2 )
  **  (IntArray.full visited_2 vertex_count_2 after_values )
).

Definition dfs_adjacency_list_entail_wit_8_1 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (after_set: (Z -> Prop)) (after_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set after_set )) (PreH18 : (after_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited ((@app Z) (done) (((@cons Z) (neighbor) ((@nil Z))))) after_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH21 : (ZSimpleGraph.visited_values g after_values after_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (IntArray.full visited_2 vertex_count_2 after_values )
|--
  EX (next_set: (Z -> Prop))  (next_values: (@list Z))  (row_head_2: Z)  (next_2: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set next_set ) ”
  &&  “ (next_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited ((@app Z) (done_2) (((@cons Z) (neighbor) ((@nil Z))))) next_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g next_values next_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next_2)
  **  (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2 )
  **  (IntArray.full visited_2 vertex_count_2 next_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (vertex: Z) (after_set: (Z -> Prop)) (after_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set after_set )) (PreH18 : (after_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited ((@app Z) (done) (((@cons Z) (neighbor) ((@nil Z))))) after_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (after_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH21 : (ZSimpleGraph.visited_values g after_values after_set )),
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
|--
  EX (next_set: (Z -> Prop))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set next_set ) ”
  &&  “ (next_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited ((@app Z) (done_2) (((@cons Z) (neighbor) ((@nil Z))))) next_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g after_values next_set ) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) edge_value done_addrs_2 done_2 )
  **  (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2 )
).

Definition dfs_adjacency_list_entail_wit_8_2 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (read_set: (Z -> Prop)) (read_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (((@Znth Z) (neighbor) (read_values) (0)) <> 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex )) (PreH6 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH7 : (0 <= vertex)) (PreH8 : (vertex < vertex_count_2)) (PreH9 : (0 <= neighbor)) (PreH10 : (neighbor < vertex_count_2)) (PreH11 : (edge_value <> 0)) (PreH12 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH13 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH14 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH15 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH16 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH17 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH18 : (DFSAdjacencyList.visited_extension visited_set read_set )) (PreH19 : (read_set vertex )) (PreH20 : (DFSAdjacencyList.all_visited done read_set )) (PreH21 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH22 : (ZSimpleGraph.visited_values g read_values read_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) (read_values) (0)))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 read_values )
|--
  EX (next_set: (Z -> Prop))  (next_values: (@list Z))  (row_head_2: Z)  (next_2: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set next_set ) ”
  &&  “ (next_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited ((@app Z) (done_2) (((@cons Z) (neighbor) ((@nil Z))))) next_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g next_values next_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 edge_value done_addrs_2 done_2 )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next_2)
  **  (DFSAdjacencyList.addressed_sll next_2 rest_addrs_2 rest_2 )
  **  (IntArray.full visited_2 vertex_count_2 next_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (read_set: (Z -> Prop)) (read_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (((@Znth Z) (neighbor) (read_values) (0)) <= INT_MAX)) (PreH2 : (((@Znth Z) (neighbor) (read_values) (0)) >= INT_MIN)) (PreH3 : (((@Znth Z) (neighbor) (read_values) (0)) <> 0)) (PreH4 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH5 : (0 < vertex_count_2)) (PreH6 : (vertex_count_2 < INT_MAX)) (PreH7 : (ZSimpleGraph.vertex_valid g vertex )) (PreH8 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH9 : (0 <= vertex)) (PreH10 : (vertex < vertex_count_2)) (PreH11 : (0 <= neighbor)) (PreH12 : (neighbor < vertex_count_2)) (PreH13 : (edge_value <> 0)) (PreH14 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH15 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH16 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH17 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH18 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH19 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH20 : (DFSAdjacencyList.visited_extension visited_set read_set )) (PreH21 : (read_set vertex )) (PreH22 : (DFSAdjacencyList.all_visited done read_set )) (PreH23 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (read_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH24 : (ZSimpleGraph.visited_values g read_values read_set )),
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (((visited_2 + (neighbor * sizeof(INT)))) # Int  |-> ((@Znth Z) (neighbor) (read_values) (0)))
  **  (IntArray.missing_i visited_2 neighbor 0 vertex_count_2 read_values )
|--
  EX (next_set: (Z -> Prop))  (next_values: (@list Z))  (done_addrs_2: (@list Z))  (rest_addrs_2: (@list Z))  (done_2: (@list Z))  (rest_2: (@list Z)) ,
  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (((@cons Z) (edge_value) (rest_addrs_2))))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (((@cons Z) (neighbor) (rest_2))))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set next_set ) ”
  &&  “ (next_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited ((@app Z) (done_2) (((@cons Z) (neighbor) ((@nil Z))))) next_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g next_values next_set ) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) edge_value done_addrs_2 done_2 )
  **  (DFSAdjacencyList.addressed_sll next rest_addrs_2 rest_2 )
  **  (IntArray.full visited_2 vertex_count_2 next_values )
).

Definition dfs_adjacency_list_entail_wit_9 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (next_set: (Z -> Prop)) (next_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set next_set )) (PreH18 : (next_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited ((@app Z) (done) (((@cons Z) (neighbor) ((@nil Z))))) next_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH21 : (ZSimpleGraph.visited_values g next_values next_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
  **  (IntArray.full visited_2 vertex_count_2 next_values )
|--
  EX (loop_set: (Z -> Prop))  (loop_values: (@list Z))  (row_head_2: Z)  (row_2: (@list Z))  (row_node_addrs_2: (@list Z))  (done_addrs_2: (@list Z))  (todo_addrs: (@list Z))  (done_2: (@list Z))  (todo: (@list Z)) ,
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (row_head_2 = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs_2 = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row_2 = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs_2 = ((@app Z) (done_addrs_2) (todo_addrs))) ”
  &&  “ (row_2 = ((@app Z) (done_2) (todo))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set loop_set ) ”
  &&  “ (loop_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 loop_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g loop_values loop_set ) ”
  &&  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head_2)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head_2 next done_addrs_2 done_2 )
  **  (DFSAdjacencyList.addressed_sll next todo_addrs todo )
  **  (IntArray.full visited_2 vertex_count_2 loop_values )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (vertex: Z) (next_set: (Z -> Prop)) (next_values: (@list Z)) (edge_value: Z) (row_head: Z) (next: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (neighbor <= INT_MAX)) (PreH2 : (neighbor >= INT_MIN)) (PreH3 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH4 : (0 < vertex_count_2)) (PreH5 : (vertex_count_2 < INT_MAX)) (PreH6 : (ZSimpleGraph.vertex_valid g vertex )) (PreH7 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH8 : (0 <= vertex)) (PreH9 : (vertex < vertex_count_2)) (PreH10 : (0 <= neighbor)) (PreH11 : (neighbor < vertex_count_2)) (PreH12 : (edge_value <> 0)) (PreH13 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH14 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH15 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH16 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH17 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH18 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH19 : (DFSAdjacencyList.visited_extension visited_set next_set )) (PreH20 : (next_set vertex )) (PreH21 : (DFSAdjacencyList.all_visited ((@app Z) (done) (((@cons Z) (neighbor) ((@nil Z))))) next_set )) (PreH22 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (next_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH23 : (ZSimpleGraph.visited_values g next_values next_set )),
  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  ((&((edge_value)  # "list" ->ₛ "data")) # Int  |-> neighbor)
  **  ((&((edge_value)  # "list" ->ₛ "next")) # Ptr  |-> next)
  **  (DFSAdjacencyList.addressed_sll next rest_addrs rest )
|--
  EX (loop_set: (Z -> Prop))  (done_addrs_2: (@list Z))  (todo_addrs: (@list Z))  (done_2: (@list Z))  (todo: (@list Z)) ,
  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))) = ((@app Z) (done_addrs_2) (todo_addrs))) ”
  &&  “ (((@Znth (@list Z)) (vertex) (rows) ((@nil Z))) = ((@app Z) (done_2) (todo))) ”
  &&  “ (((@Zlength Z) (done_addrs_2)) = ((@Zlength Z) (done_2))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set loop_set ) ”
  &&  “ (loop_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done_2 loop_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g next_values loop_set ) ”
  &&  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg ((@Znth Z) (vertex) (row_ptrs) (0)) next done_addrs_2 done_2 )
  **  (DFSAdjacencyList.addressed_sll next todo_addrs todo )
).

Definition dfs_adjacency_list_return_wit_1 :=
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (loop_set: (Z -> Prop)) (loop_values: (@list Z)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (todo_addrs: (@list Z)) (done: (@list Z)) (todo: (@list Z))  (PreH1 : (edge_value = 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH9 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH10 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH11 : (row_node_addrs = ((@app Z) (done_addrs) (todo_addrs)))) (PreH12 : (row = ((@app Z) (done) (todo)))) (PreH13 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set )) (PreH15 : (loop_set vertex )) (PreH16 : (DFSAdjacencyList.all_visited done loop_set )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo )
  **  (IntArray.full visited_2 vertex_count_2 loop_values )
|--
  EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g low_visited_set )
) \/
(
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (loop_set: (Z -> Prop)) (loop_values: (@list Z)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (todo_addrs: (@list Z)) (done: (@list Z)) (todo: (@list Z))  (PreH1 : (edge_value = 0)) (PreH2 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH3 : (0 < vertex_count_2)) (PreH4 : (vertex_count_2 < INT_MAX)) (PreH5 : (ZSimpleGraph.vertex_valid g vertex )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH9 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH10 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH11 : (row_node_addrs = ((@app Z) (done_addrs) (todo_addrs)))) (PreH12 : (row = ((@app Z) (done) (todo)))) (PreH13 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH14 : (DFSAdjacencyList.visited_extension visited_set loop_set )) (PreH15 : (loop_set vertex )) (PreH16 : (DFSAdjacencyList.all_visited done loop_set )) (PreH17 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (loop_set)) (DFSAdjacencyList.dfs_loop (g) (vertex)) X )) (PreH18 : (ZSimpleGraph.visited_values g loop_values loop_set )),
  (((adjacency + (vertex * sizeof(PTR)))) # Ptr  |-> row_head)
  **  (DFSAdjacencyList.graph_except adjacency g row_ptrs node_addrs rows vertex )
  **  (DFSAdjacencyList.addressed_sllseg row_head edge_value done_addrs done )
  **  (DFSAdjacencyList.addressed_sll edge_value todo_addrs todo )
  **  (IntArray.full visited_2 vertex_count_2 loop_values )
|--
  EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g low_visited_set )
).

Definition dfs_adjacency_list_partial_solve_wit_1 :=
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (values: (@list Z))  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (0 <= vertex)) (PreH6 : (vertex < vertex_count_2)) (PreH7 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X )) (PreH8 : (ZSimpleGraph.visited_values g values visited_set )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (IntArray.full visited_2 vertex_count_2 values )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X ) ”
  &&  “ (ZSimpleGraph.visited_values g values visited_set ) ”
  &&  (((visited_2 + (vertex * sizeof(INT)))) # Int  |->_)
  **  (IntArray.missing_i visited_2 vertex 0 vertex_count_2 values )
  **  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
.

Definition dfs_adjacency_list_partial_solve_wit_2 :=
forall (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) (call_set: (Z -> Prop)) (edge_value: Z) (row_head: Z) (row: (@list Z)) (row_node_addrs: (@list Z)) (done_addrs: (@list Z)) (rest_addrs: (@list Z)) (done: (@list Z)) (rest: (@list Z)) (neighbor: Z)  (PreH1 : (vertex_count_2 = (ZSimpleGraph.vertex_count (g)))) (PreH2 : (0 < vertex_count_2)) (PreH3 : (vertex_count_2 < INT_MAX)) (PreH4 : (ZSimpleGraph.vertex_valid g vertex )) (PreH5 : (ZSimpleGraph.vertex_valid g neighbor )) (PreH6 : (0 <= vertex)) (PreH7 : (vertex < vertex_count_2)) (PreH8 : (0 <= neighbor)) (PreH9 : (neighbor < vertex_count_2)) (PreH10 : (edge_value <> 0)) (PreH11 : (row_head = ((@Znth Z) (vertex) (row_ptrs) (0)))) (PreH12 : (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z))))) (PreH13 : (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z))))) (PreH14 : (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs)))))) (PreH15 : (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest)))))) (PreH16 : (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done)))) (PreH17 : (DFSAdjacencyList.visited_extension visited_set call_set )) (PreH18 : (call_set vertex )) (PreH19 : (DFSAdjacencyList.all_visited done call_set )) (PreH20 : ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X )),
  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g call_set )
|--
  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X ) ”
  &&  “ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (ZSimpleGraph.vertex_valid g neighbor ) ”
  &&  “ (0 <= vertex) ”
  &&  “ (vertex < vertex_count_2) ”
  &&  “ (0 <= neighbor) ”
  &&  “ (neighbor < vertex_count_2) ”
  &&  “ (edge_value <> 0) ”
  &&  “ (row_head = ((@Znth Z) (vertex) (row_ptrs) (0))) ”
  &&  “ (row_node_addrs = ((@Znth (@list Z)) (vertex) (node_addrs) ((@nil Z)))) ”
  &&  “ (row = ((@Znth (@list Z)) (vertex) (rows) ((@nil Z)))) ”
  &&  “ (row_node_addrs = ((@app Z) (done_addrs) (((@cons Z) (edge_value) (rest_addrs))))) ”
  &&  “ (row = ((@app Z) (done) (((@cons Z) (neighbor) (rest))))) ”
  &&  “ (((@Zlength Z) (done_addrs)) = ((@Zlength Z) (done))) ”
  &&  “ (DFSAdjacencyList.visited_extension visited_set call_set ) ”
  &&  “ (call_set vertex ) ”
  &&  “ (DFSAdjacencyList.all_visited done call_set ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (call_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit unit) ((DFSAdjacencyList.dfs_program (g) (neighbor))) ((DFSAdjacencyList.dfs_continue (g) (vertex)))) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g call_set )
.

(* Shallow FunAssertion specs for dfs_adjacency_list. *)
Definition dfs_adjacency_list_sig : FuncSig := ([ *  * struct "list"; i32;  * i32; i32], void)%ctype.

Definition dfs_adjacency_list_low_level_spec : naive_C_Rules.Spec dfs_adjacency_list_sig :=
  fun F =>
ALL (g: G),
ALL (row_ptrs: (@list Z)),
ALL (node_addrs: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (X: (unit -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * struct "list"; i32;  * i32; i32], void)%ctype
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g) (vertex)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set )))
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g low_visited_set )))
  F.

Definition dfs_adjacency_list_bind_spec : naive_C_Rules.Spec dfs_adjacency_list_sig :=
  fun F =>
ALL B : Type,
ALL (g: G),
ALL (row_ptrs: (@list Z)),
ALL (node_addrs: (@list (@list Z))),
ALL (rows: (@list (@list Z))),
ALL (visited_set: (Z -> Prop)),
ALL (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))),
ALL (X: (B -> ((Z -> Prop) -> Prop))),
HoareFun ([ *  * struct "list"; i32;  * i32; i32], void)%ctype
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyList.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set )))
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g bind_visited_set )))
  F.

Definition dfs_adjacency_list_high_level_spec : naive_C_Rules.Spec dfs_adjacency_list_sig :=
  fun F =>
ALL (g: G),
ALL (initial_visited_set: (Z -> Prop)),
HoareFun ([ *  * struct "list"; i32;  * i32; i32], void)%ctype
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) =>
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyList.empty_visited initial_visited_set ) ”
  &&  (DFSAdjacencyList.graph adjacency g )
  **  (DFSAdjacencyList.visited visited_2 g initial_visited_set )))
  (fun '((_ as adjacency), ((_ as vertex_count_2), ((_ as visited_2), (_ as vertex)))) (_ : unit) =>
  (EX (high_visited_set: (Z -> Prop)) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyList.is_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyList.is_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (DFSAdjacencyList.graph adjacency g )
  **  (DFSAdjacencyList.visited visited_2 g high_visited_set )))
  F.

Definition dfs_adjacency_list_low_level_spec_entail_bind_spec :=
forall (B: Type) (g: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (c: (unit -> (@ StateRelMonad.M  (Z -> Prop) B))) (X: (B -> ((Z -> Prop) -> Prop))) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (visited_set)) ((@Monad.bind ( StateRelMonad.M  (Z -> Prop)) _ unit B) ((DFSAdjacencyList.dfs_program (g) (vertex))) (c)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g visited_set ))
|--
EX (g_2: G) (row_ptrs_2: (@list Z)) (node_addrs_2: (@list (@list Z))) (rows_2: (@list (@list Z))) (visited_set_2: (Z -> Prop)) (X_2: (unit -> ((Z -> Prop) -> Prop))) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g_2 vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set_2)) (DFSAdjacencyList.dfs_program (g_2) (vertex)) X_2 ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs_2 node_addrs_2 rows_2 )
  **  (DFSAdjacencyList.visited visited_2 g_2 visited_set_2 ))
  **
  (  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set_2 low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X_2 ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs_2 node_addrs_2 rows_2 )
  **  (DFSAdjacencyList.visited visited_2 g_2 low_visited_set ))
  -*
  (EX (bind_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set bind_visited_set ) ”
  &&  “ (bind_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) B) ((@eq (Z -> Prop)) (bind_visited_set)) ((@applyf unit (@ StateRelMonad.M  (Z -> Prop) B)) (c) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g bind_visited_set )))
.

Definition dfs_adjacency_list_low_level_spec_entail_high_level_spec :=
forall (g: G) (initial_visited_set: (Z -> Prop)) (adjacency: Z) (vertex_count_2: Z) (visited_2: Z) (vertex: Z) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g vertex ) ”
  &&  “ (DFSAdjacencyList.empty_visited initial_visited_set ) ”
  &&  (DFSAdjacencyList.graph adjacency g )
  **  (DFSAdjacencyList.visited visited_2 g initial_visited_set ))
|--
EX (g_2: G) (row_ptrs: (@list Z)) (node_addrs: (@list (@list Z))) (rows: (@list (@list Z))) (visited_set: (Z -> Prop)) (X: (unit -> ((Z -> Prop) -> Prop))) ,
  (“ (vertex_count_2 = (ZSimpleGraph.vertex_count (g_2))) ”
  &&  “ (0 < vertex_count_2) ”
  &&  “ (vertex_count_2 < INT_MAX) ”
  &&  “ (ZSimpleGraph.vertex_valid g_2 vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (visited_set)) (DFSAdjacencyList.dfs_program (g_2) (vertex)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g_2 visited_set ))
  **
  (  (EX (low_visited_set: (Z -> Prop)) ,
  “ (DFSAdjacencyList.visited_extension visited_set low_visited_set ) ”
  &&  “ (low_visited_set vertex ) ”
  &&  “ ((@safeExec (Z -> Prop) unit) ((@eq (Z -> Prop)) (low_visited_set)) ((@Monad.ret ( StateRelMonad.M  (Z -> Prop)) _ unit) (tt)) X ) ”
  &&  (DFSAdjacencyList.store_graph adjacency g_2 row_ptrs node_addrs rows )
  **  (DFSAdjacencyList.visited visited_2 g_2 low_visited_set ))
  -*
  (EX (high_visited_set: (Z -> Prop)) ,
  “ forall (v : Z), ((high_visited_set v ) -> (DFSAdjacencyList.is_reachable g vertex v )) ”
  &&  “ forall (v : Z), ((DFSAdjacencyList.is_reachable g vertex v ) -> (high_visited_set v )) ”
  &&  (DFSAdjacencyList.graph adjacency g )
  **  (DFSAdjacencyList.visited visited_2 g high_visited_set )))
.

Module Type VC_Correct.

Include safeexec_Strategy_Correct.
Include sll_Strategy_Correct.

Axiom proof_of_dfs_adjacency_list_safety_wit_1 : dfs_adjacency_list_safety_wit_1.
Axiom proof_of_dfs_adjacency_list_safety_wit_2 : dfs_adjacency_list_safety_wit_2.
Axiom proof_of_dfs_adjacency_list_safety_wit_3 : dfs_adjacency_list_safety_wit_3.
Axiom proof_of_dfs_adjacency_list_entail_wit_1 : dfs_adjacency_list_entail_wit_1.
Axiom proof_of_dfs_adjacency_list_entail_wit_2 : dfs_adjacency_list_entail_wit_2.
Axiom proof_of_dfs_adjacency_list_entail_wit_3 : dfs_adjacency_list_entail_wit_3.
Axiom proof_of_dfs_adjacency_list_entail_wit_4 : dfs_adjacency_list_entail_wit_4.
Axiom proof_of_dfs_adjacency_list_entail_wit_5 : dfs_adjacency_list_entail_wit_5.
Axiom proof_of_dfs_adjacency_list_entail_wit_6 : dfs_adjacency_list_entail_wit_6.
Axiom proof_of_dfs_adjacency_list_entail_wit_7 : dfs_adjacency_list_entail_wit_7.
Axiom proof_of_dfs_adjacency_list_entail_wit_8_1 : dfs_adjacency_list_entail_wit_8_1.
Axiom proof_of_dfs_adjacency_list_entail_wit_8_2 : dfs_adjacency_list_entail_wit_8_2.
Axiom proof_of_dfs_adjacency_list_entail_wit_9 : dfs_adjacency_list_entail_wit_9.
Axiom proof_of_dfs_adjacency_list_return_wit_1 : dfs_adjacency_list_return_wit_1.
Axiom proof_of_dfs_adjacency_list_partial_solve_wit_1 : dfs_adjacency_list_partial_solve_wit_1.
Axiom proof_of_dfs_adjacency_list_partial_solve_wit_2 : dfs_adjacency_list_partial_solve_wit_2.
Axiom proof_of_dfs_adjacency_list_low_level_spec_entail_bind_spec : dfs_adjacency_list_low_level_spec_entail_bind_spec.
Axiom proof_of_dfs_adjacency_list_low_level_spec_entail_high_level_spec : dfs_adjacency_list_low_level_spec_entail_high_level_spec.

End VC_Correct.
