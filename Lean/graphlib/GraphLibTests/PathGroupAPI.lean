import GraphLib.reachable.path_basic
import GraphLib.reachable.vpath
import GraphLib.reachable.Zweight
import GraphLib.reachable.epath
import Lean.Util.CollectAxioms

#check GraphLib.is_path
#check GraphLib.is_empty_path
#check GraphLib.interior
#check GraphLib.is_path_through_vset
#check GraphLib.is_simple_path
#check GraphLib.valid_vpath
#check GraphLib.valid_vpath_not_nil
#check GraphLib.valid_vpath_empty
#check GraphLib.valid_vpath_empty_inv
#check GraphLib.single_vpath_valid
#check GraphLib.valid_vpath_single_inv
#check GraphLib.valid_vpath_app
#check GraphLib.valid_vpath_inv_1n
#check GraphLib.valid_vpath_cons_inv
#check GraphLib.valid_vpath_start
#check GraphLib.valid_vpath_cons
#check GraphLib.valid_vpath_app_inv
#check GraphLib.valid_vpath_ind_1n
#check GraphLib.valid_vpath_ind_n1
#check GraphLib.valid_vpath_inv_n1
#check GraphLib.valid_vpath_end
#check GraphLib.valid_vpath_snoc
#check GraphLib.valid_vpath_snoc_inv
#check GraphLib.valid_vpath_reachable
#check GraphLib.reachable_valid_vpath
#check GraphLib.is_simple_vpath
#check GraphLib.valid_vpath_remove_cycle
#check GraphLib.valid_vpath_simple
#check GraphLib.is_vpath_through_exactly_vset
#check GraphLib.is_vpath_through_exactly_vset_correct
#check GraphLib.EdgeWeight
#check GraphLib.Zlist_sum
#check GraphLib.Zlist_sum_cons
#check GraphLib.Zlist_sum_app
#check GraphLib.path_weight
#check GraphLib.min_weight_path
#check GraphLib.min_weight_distance
#check GraphLib.min_weight_path_in_vset
#check GraphLib.min_weight_distance_in_vset
#check GraphLib.weight
#check GraphLib.Build_EdgeWeight
#check GraphLib.valid_epath
#check GraphLib.valid_epath_empty
#check GraphLib.valid_epath_nil_inv
#check GraphLib.valid_epath_single
#check GraphLib.valid_epath_single_inv
#check GraphLib.valid_epath_app
#check GraphLib.valid_epath_cons_inv
#check GraphLib.valid_epath_app_inv
#check GraphLib.valid_epath_cons
#check GraphLib.valid_epath_snoc
#check GraphLib.valid_epath_snoc_inv
#check GraphLib.valid_epath_ind_1n
#check GraphLib.valid_epath_ind_n1
#check GraphLib.valid_epath_inv_n1
#check GraphLib.valid_epath_inv_1n
#check GraphLib.valid_epath_reachable
#check GraphLib.valid_epath_reachable_without
#check GraphLib.reachable_valid_epath
#check GraphLib.reachable_without_valid_epath
#check GraphLib.valid_epath_rev
#check GraphLib.valid_epath_cross
#check GraphLib.is_simple_epath
#check GraphLib.valid_epath_shorten_cycle
#check GraphLib.valid_epath_simple
#check GraphLib.valid_epath_simple_directed
#check GraphLib.valid_epath_simple_Forall
#check GraphLib.is_epath_through_exactly_vset
#check GraphLib.is_epath_through_vset
#check GraphLib.is_epath_through_vset_Proper
#check GraphLib.is_epath_through_vset_nil
#check GraphLib.is_epath_through_vset_single
#check GraphLib.is_epath_through_vset_subset
#check GraphLib.step_aux_unique_end
#check GraphLib.step_aux_unique_start
#check GraphLib.valid_epath_unique_end
#check GraphLib.valid_epath_unique_start
#check GraphLib.is_epath_through_vset_app
#check GraphLib.is_epath_through_vset_union
#check GraphLib.is_epath_through_vset_cons
#check GraphLib.is_epath_through_vset_split
#check GraphLib.is_epath_through_vset_greedy_cut
#check GraphLib.is_epath_through_vset_app_inv
#check GraphLib.epath_weight
#check GraphLib.epath_weight_nil
#check GraphLib.epath_weight_single
#check GraphLib.epath_weight_cons
#check GraphLib.epath_weight_app_assoc
#check GraphLib.min_object_weight_epath
#check GraphLib.min_value_weight_epath
#check GraphLib.min_object_weight_epath_in_vset
#check GraphLib.min_value_weight_epath_in_vset
#check GraphLib.min_value_weight_epath_in_vset_Proper
#check GraphLib.min_value_weight_epath_unique
#check GraphLib.min_value_weight_epath_in_vset_subset
#check GraphLib.min_value_weight_epath_in_vset_universe
#check GraphLib.min_value_weight_epath_in_vset_determin

open Lean GraphLib

private def binders : Expr -> List Bool
  | .forallE _ _ body info => (info == .default) :: binders body
  | .mdata _ body => binders body
  | _ => []

run_cmd do
  -- Counts are from Coq About/Arguments; terminal Not and Proper stay wrapped in Lean.
  let groups : List (Nat × Nat × List Name) := [
    (7, 4, [``is_path, ``is_simple_path, ``valid_vpath, ``is_simple_vpath,
      ``valid_epath, ``valid_epath_nil_inv, ``is_simple_epath]),
    (8, 1, [``is_empty_path]), (1, 1, [``interior]),
    (7, 5, [``is_path_through_vset, ``valid_vpath_not_nil, ``valid_vpath_empty_inv,
      ``is_vpath_through_exactly_vset, ``valid_epath_single_inv,
      ``is_epath_through_exactly_vset, ``is_epath_through_vset]),
    (8, 2, [``valid_vpath_empty, ``path_weight, ``valid_epath_empty]),
    (8, 4, [``single_vpath_valid, ``min_weight_path, ``min_weight_distance,
      ``min_object_weight_epath, ``min_value_weight_epath]),
    (7, 6, [``valid_vpath_single_inv]), (8, 8, [``valid_vpath_app, ``valid_epath_app]),
    (11, 5, [``valid_vpath_inv_1n, ``valid_vpath_cons_inv, ``valid_vpath_start,
      ``valid_vpath_inv_n1, ``valid_vpath_end, ``valid_vpath_reachable, ``valid_vpath_simple,
      ``is_vpath_through_exactly_vset_correct, ``valid_epath_inv_n1, ``valid_epath_inv_1n,
      ``valid_epath_reachable]),
    (11, 7, [``valid_vpath_cons, ``valid_vpath_app_inv, ``valid_vpath_snoc, ``valid_epath_reachable_without]),
    (11, 8, [``valid_vpath_ind_1n, ``valid_vpath_ind_n1, ``valid_vpath_remove_cycle,
      ``valid_epath_ind_1n, ``valid_epath_ind_n1, ``valid_epath_cross]),
    (11, 6, [``valid_vpath_snoc_inv, ``valid_epath_cons_inv, ``valid_epath_app_inv, ``valid_epath_snoc_inv]),
    (11, 4, [``reachable_valid_vpath]), (0, 2, [``EdgeWeight, ``Zlist_sum_cons, ``Zlist_sum_app]),
    (0, 1, [``Zlist_sum]), (0, 3, [``Build_EdgeWeight]), (3, 2, [``weight, ``epath_weight]),
    (8, 5, [``min_weight_path_in_vset, ``min_weight_distance_in_vset, ``valid_epath_single,
      ``min_object_weight_epath_in_vset, ``min_value_weight_epath_in_vset]),
    (9, 8, [``valid_epath_cons, ``valid_epath_snoc]), (10, 4, [``reachable_valid_epath]),
    (10, 5, [``reachable_without_valid_epath]), (12, 5, [``valid_epath_rev]),
    (7, 0, [``is_epath_through_vset_Proper]), (8, 3, [``is_epath_through_vset_nil]),
    (8, 6, [``is_epath_through_vset_single, ``step_aux_unique_end, ``step_aux_unique_start]),
    (7, 8, [``is_epath_through_vset_subset]), (14, 6, [``valid_epath_unique_end, ``valid_epath_unique_start,
      ``is_epath_through_vset_split, ``is_epath_through_vset_greedy_cut]),
    (14, 9, [``is_epath_through_vset_app, ``is_epath_through_vset_cons]),
    (14, 8, [``is_epath_through_vset_union]), (12, 8, [``is_epath_through_vset_app_inv]),
    (4, 0, [``epath_weight_nil]), (4, 1, [``epath_weight_single]),
    (3, 3, [``epath_weight_cons, ``epath_weight_app_assoc]),
    (8, 0, [``min_value_weight_epath_in_vset_Proper]), (9, 6, [``min_value_weight_epath_unique]),
    (9, 9, [``min_value_weight_epath_in_vset_subset]), (9, 7, [``min_value_weight_epath_in_vset_universe]),
    (9, 10, [``min_value_weight_epath_in_vset_determin])]
  let mut contracts : List (Name × List Bool) := []
  for (omitted, explicit, names) in groups do
    for name in names do
      contracts := (name, List.replicate omitted false ++ List.replicate explicit true) :: contracts
  for (name, middle, explicit) in [(``valid_epath_shorten_cycle, [true, false], 7),
      (``valid_epath_simple, [true, false], 4), (``valid_epath_simple_Forall, [true, false], 6),
      (``valid_epath_simple_directed, [true, false, false], 4)] do
    contracts := (name, List.replicate 11 false ++ middle ++ List.replicate explicit true) :: contracts
  unless contracts.length == 97 && (contracts.map Prod.fst).eraseDups.length == 97 do
    throwError "incomplete path-group binder contracts"
  for (name, expected) in contracts do
    let info ← getConstInfo name
    unless binders info.type == expected do
      throwError "source binder mismatch: {name}: {binders info.type} != {expected}"
    for ax in (← collectAxioms name) do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
  let env ← getEnv
  unless isClass env ``EdgeWeight do throwError "EdgeWeight must remain a class"
  for name in [``is_epath_through_vset_Proper, ``min_value_weight_epath_in_vset_Proper] do
    unless Meta.isInstanceCore env name do throwError "missing Proper instance: {name}"

#print axioms GraphLib.valid_vpath_simple
#print axioms GraphLib.valid_epath_shorten_cycle
#print axioms GraphLib.valid_epath_simple_Forall
#print axioms GraphLib.is_epath_through_vset_split
#print axioms GraphLib.min_value_weight_epath_unique
