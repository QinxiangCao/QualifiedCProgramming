import GraphLib
import Lean

set_option warningAsError true

-- Generated name inventory; semantic contracts are in AlgorithmsContracts and TarjanContracts.
#check GraphLib.examples.floyd.floyd_warshall_update_start
#check GraphLib.examples.floyd.floyd_warshall_update_end
#check GraphLib.examples.floyd.floyd_warshall_step_spec
#check GraphLib.examples.dijkstra.non_neg_epath
#check GraphLib.examples.dijkstra.non_neg_loop
#check GraphLib.examples.dijkstra.valid_epath_non_neg
#check GraphLib.examples.dijkstra.min_value_weight_epath_refl
#check GraphLib.examples.dijkstra.min_value_weight_epath_in_vset_refl
#check GraphLib.examples.dijkstra.nat_min_bounded
#check GraphLib.examples.dijkstra.nat_min_strong
#check GraphLib.examples.dijkstra.Z_min_strong
#check GraphLib.examples.dijkstra.min_value_weight_epath_in_vset_exist
#check GraphLib.examples.dijkstra.min_value_weight_epath_exist
#check GraphLib.examples.dijkstra.dijkstra_greedy_choice_correct
#check GraphLib.examples.dijkstra.dijkstra_visited_keep
#check GraphLib.examples.dijkstra.dijkstra_relax_edge_correct
#check GraphLib.examples.dijkstra.dijkstra_relax_edge_correct'
#check GraphLib.examples.prim.tree_addEdge_have_circuit
#check GraphLib.examples.prim.addEdge2_replace_edge_connected
#check GraphLib.examples.prim.addEdge2_delete_circuit_no_circuit
#check GraphLib.examples.prim.addEdge2_delete_circuit_tree
#check GraphLib.examples.prim.circuit_have_pair_cross_edge
#check GraphLib.examples.prim.prim_step
#check GraphLib.examples.kruskal.addEdge0_epath_new_to_old
#check GraphLib.examples.kruskal.kruskal_step
#check GraphLib.examples.tarjan.OriginalGraphType
#check GraphLib.examples.tarjan.OriginalGraphProp
#check GraphLib.examples.tarjan.original_step_aux
#check GraphLib.examples.tarjan.OriginalGraph_graph
#check GraphLib.examples.tarjan.OriginalGraph_gvalid
#check GraphLib.examples.tarjan.OriginalGraph_stepvalid
#check GraphLib.examples.tarjan.OriginalGraph_noemptyedge
#check GraphLib.examples.tarjan.OriginalGraph_stepuniqueundirected
#check GraphLib.examples.tarjan.OriginalGraph_undirected
#check GraphLib.examples.tarjan.Original_finitegraph
#check GraphLib.examples.tarjan.RootedTreeType
#check GraphLib.examples.tarjan.RootedTreeProp
#check GraphLib.examples.tarjan.rt_vvalid
#check GraphLib.examples.tarjan.rt_evalid
#check GraphLib.examples.tarjan.rt_step_aux
#check GraphLib.examples.tarjan.Rootedtree_graph
#check GraphLib.examples.tarjan.Rootedtree_gvalid
#check GraphLib.examples.tarjan.Rootedtree_stepvalid
#check GraphLib.examples.tarjan.Rootedtree_noemptyedge
#check GraphLib.examples.tarjan.Rootedtree_directedgragh
#check GraphLib.examples.tarjan.RootedTree_finitegraph
#check GraphLib.examples.tarjan.Rootedtree_forest
#check GraphLib.examples.tarjan.Rootedtree_prop
#check GraphLib.examples.tarjan.simple_graph
#check GraphLib.examples.tarjan.no_cross_edge
#check GraphLib.examples.tarjan.reachable_visited
#check GraphLib.examples.tarjan.step_without_tree
#check GraphLib.examples.tarjan.subtree_step
#check GraphLib.examples.tarjan.low_tree
#check GraphLib.examples.tarjan.is_low_v
#check GraphLib.examples.tarjan.is_low
#check GraphLib.examples.tarjan.low_valid_v
#check GraphLib.examples.tarjan.low_valid
#check GraphLib.examples.tarjan.low_valid1
#check GraphLib.examples.tarjan.low_valid2
#check GraphLib.examples.tarjan.low_intros
#check GraphLib.examples.tarjan.low_witness
#check GraphLib.examples.tarjan.low_bound
#check GraphLib.examples.tarjan.subtree_decompose
#check GraphLib.examples.tarjan.subtree_step_decompose
#check GraphLib.examples.tarjan.low_tree_decompose
#check GraphLib.examples.tarjan.low_valid_induction
#check GraphLib.examples.tarjan.low_valid_induction_is_low
#check GraphLib.examples.tarjan.low_valid_implies_is_low
#check GraphLib.examples.tarjan.closed_offspring
#check GraphLib.examples.tarjan.father_unreachable
#check GraphLib.examples.tarjan.tarjan
#check GraphLib.examples.tarjan.tree_path_safe
#check GraphLib.examples.tarjan.reachable_edge
#check GraphLib.examples.tarjan.tarjan_trivial
#check GraphLib.examples.tarjan.original_vvalid
#check GraphLib.examples.tarjan.original_step
#check GraphLib.examples.tarjan.original_step_fst
#check GraphLib.examples.tarjan.original_step_snd
#check GraphLib.examples.tarjan.original_listV
#check GraphLib.examples.tarjan.Build_OriginalGraphType
#check GraphLib.examples.tarjan.original_step_fst_valid
#check GraphLib.examples.tarjan.original_step_snd_valid
#check GraphLib.examples.tarjan.original_finite_vertices
#check GraphLib.examples.tarjan.Build_OriginalGraphProp
#check GraphLib.examples.tarjan.original_vx
#check GraphLib.examples.tarjan.original_vy
#check GraphLib.examples.tarjan.original_ve
#check GraphLib.examples.tarjan.original_vH
#check GraphLib.examples.tarjan.Build_original_step_aux
#check GraphLib.examples.tarjan.vset
#check GraphLib.examples.tarjan.theroot
#check GraphLib.examples.tarjan.parent
#check GraphLib.examples.tarjan.edge
#check GraphLib.examples.tarjan.listV
#check GraphLib.examples.tarjan.Build_RootedTreeType
#check GraphLib.examples.tarjan.root_no_edge
#check GraphLib.examples.tarjan.edge_some
#check GraphLib.examples.tarjan.edge_unique
#check GraphLib.examples.tarjan.root_valid
#check GraphLib.examples.tarjan.parent_valid
#check GraphLib.examples.tarjan.path_exist
#check GraphLib.examples.tarjan.finite_vertices
#check GraphLib.examples.tarjan.Build_RootedTreeProp
#check GraphLib.examples.tarjan.vx
#check GraphLib.examples.tarjan.vy
#check GraphLib.examples.tarjan.ve
#check GraphLib.examples.tarjan.vp
#check GraphLib.examples.tarjan.Build_rt_step_aux

open Lean in
run_cmd do
  for name in [
    ``GraphLib.examples.floyd.floyd_warshall_update_start,
    ``GraphLib.examples.floyd.floyd_warshall_update_end,
    ``GraphLib.examples.floyd.floyd_warshall_step_spec,
    ``GraphLib.examples.dijkstra.non_neg_epath,
    ``GraphLib.examples.dijkstra.non_neg_loop,
    ``GraphLib.examples.dijkstra.valid_epath_non_neg,
    ``GraphLib.examples.dijkstra.min_value_weight_epath_refl,
    ``GraphLib.examples.dijkstra.min_value_weight_epath_in_vset_refl,
    ``GraphLib.examples.dijkstra.nat_min_bounded,
    ``GraphLib.examples.dijkstra.nat_min_strong,
    ``GraphLib.examples.dijkstra.Z_min_strong,
    ``GraphLib.examples.dijkstra.min_value_weight_epath_in_vset_exist,
    ``GraphLib.examples.dijkstra.min_value_weight_epath_exist,
    ``GraphLib.examples.dijkstra.dijkstra_greedy_choice_correct,
    ``GraphLib.examples.dijkstra.dijkstra_visited_keep,
    ``GraphLib.examples.dijkstra.dijkstra_relax_edge_correct,
    ``GraphLib.examples.dijkstra.dijkstra_relax_edge_correct',
    ``GraphLib.examples.prim.tree_addEdge_have_circuit,
    ``GraphLib.examples.prim.addEdge2_replace_edge_connected,
    ``GraphLib.examples.prim.addEdge2_delete_circuit_no_circuit,
    ``GraphLib.examples.prim.addEdge2_delete_circuit_tree,
    ``GraphLib.examples.prim.circuit_have_pair_cross_edge,
    ``GraphLib.examples.prim.prim_step,
    ``GraphLib.examples.kruskal.addEdge0_epath_new_to_old,
    ``GraphLib.examples.kruskal.kruskal_step,
    ``GraphLib.examples.tarjan.OriginalGraphType,
    ``GraphLib.examples.tarjan.OriginalGraphProp,
    ``GraphLib.examples.tarjan.original_step_aux,
    ``GraphLib.examples.tarjan.OriginalGraph_graph,
    ``GraphLib.examples.tarjan.OriginalGraph_gvalid,
    ``GraphLib.examples.tarjan.OriginalGraph_stepvalid,
    ``GraphLib.examples.tarjan.OriginalGraph_noemptyedge,
    ``GraphLib.examples.tarjan.OriginalGraph_stepuniqueundirected,
    ``GraphLib.examples.tarjan.OriginalGraph_undirected,
    ``GraphLib.examples.tarjan.Original_finitegraph,
    ``GraphLib.examples.tarjan.RootedTreeType,
    ``GraphLib.examples.tarjan.RootedTreeProp,
    ``GraphLib.examples.tarjan.rt_vvalid,
    ``GraphLib.examples.tarjan.rt_evalid,
    ``GraphLib.examples.tarjan.rt_step_aux,
    ``GraphLib.examples.tarjan.Rootedtree_graph,
    ``GraphLib.examples.tarjan.Rootedtree_gvalid,
    ``GraphLib.examples.tarjan.Rootedtree_stepvalid,
    ``GraphLib.examples.tarjan.Rootedtree_noemptyedge,
    ``GraphLib.examples.tarjan.Rootedtree_directedgragh,
    ``GraphLib.examples.tarjan.RootedTree_finitegraph,
    ``GraphLib.examples.tarjan.Rootedtree_forest,
    ``GraphLib.examples.tarjan.Rootedtree_prop,
    ``GraphLib.examples.tarjan.simple_graph,
    ``GraphLib.examples.tarjan.no_cross_edge,
    ``GraphLib.examples.tarjan.reachable_visited,
    ``GraphLib.examples.tarjan.step_without_tree,
    ``GraphLib.examples.tarjan.subtree_step,
    ``GraphLib.examples.tarjan.low_tree,
    ``GraphLib.examples.tarjan.is_low_v,
    ``GraphLib.examples.tarjan.is_low,
    ``GraphLib.examples.tarjan.low_valid_v,
    ``GraphLib.examples.tarjan.low_valid,
    ``GraphLib.examples.tarjan.low_valid1,
    ``GraphLib.examples.tarjan.low_valid2,
    ``GraphLib.examples.tarjan.low_intros,
    ``GraphLib.examples.tarjan.low_witness,
    ``GraphLib.examples.tarjan.low_bound,
    ``GraphLib.examples.tarjan.subtree_decompose,
    ``GraphLib.examples.tarjan.subtree_step_decompose,
    ``GraphLib.examples.tarjan.low_tree_decompose,
    ``GraphLib.examples.tarjan.low_valid_induction,
    ``GraphLib.examples.tarjan.low_valid_induction_is_low,
    ``GraphLib.examples.tarjan.low_valid_implies_is_low,
    ``GraphLib.examples.tarjan.closed_offspring,
    ``GraphLib.examples.tarjan.father_unreachable,
    ``GraphLib.examples.tarjan.tarjan,
    ``GraphLib.examples.tarjan.tree_path_safe,
    ``GraphLib.examples.tarjan.reachable_edge,
    ``GraphLib.examples.tarjan.tarjan_trivial,
    ``GraphLib.examples.tarjan.original_vvalid,
    ``GraphLib.examples.tarjan.original_step,
    ``GraphLib.examples.tarjan.original_step_fst,
    ``GraphLib.examples.tarjan.original_step_snd,
    ``GraphLib.examples.tarjan.original_listV,
    ``GraphLib.examples.tarjan.Build_OriginalGraphType,
    ``GraphLib.examples.tarjan.original_step_fst_valid,
    ``GraphLib.examples.tarjan.original_step_snd_valid,
    ``GraphLib.examples.tarjan.original_finite_vertices,
    ``GraphLib.examples.tarjan.Build_OriginalGraphProp,
    ``GraphLib.examples.tarjan.original_vx,
    ``GraphLib.examples.tarjan.original_vy,
    ``GraphLib.examples.tarjan.original_ve,
    ``GraphLib.examples.tarjan.original_vH,
    ``GraphLib.examples.tarjan.Build_original_step_aux,
    ``GraphLib.examples.tarjan.vset,
    ``GraphLib.examples.tarjan.theroot,
    ``GraphLib.examples.tarjan.parent,
    ``GraphLib.examples.tarjan.edge,
    ``GraphLib.examples.tarjan.listV,
    ``GraphLib.examples.tarjan.Build_RootedTreeType,
    ``GraphLib.examples.tarjan.root_no_edge,
    ``GraphLib.examples.tarjan.edge_some,
    ``GraphLib.examples.tarjan.edge_unique,
    ``GraphLib.examples.tarjan.root_valid,
    ``GraphLib.examples.tarjan.parent_valid,
    ``GraphLib.examples.tarjan.path_exist,
    ``GraphLib.examples.tarjan.finite_vertices,
    ``GraphLib.examples.tarjan.Build_RootedTreeProp,
    ``GraphLib.examples.tarjan.vx,
    ``GraphLib.examples.tarjan.vy,
    ``GraphLib.examples.tarjan.ve,
    ``GraphLib.examples.tarjan.vp,
    ``GraphLib.examples.tarjan.Build_rt_step_aux] do
    for ax in ← collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom in {name}: {ax}"
