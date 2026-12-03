import GraphLib.examples.tarjan

set_option warningAsError true

namespace GraphLibTests.TarjanContracts
open GraphLib GraphLib.examples.tarjan GraphLib.directed.rootedtree GraphLib.directed.dfstree MaxMinLib
open scoped GraphLib.examples.tarjan
universe v w
variable {V : Type v} {E : Type w}

example : Type (max 1 v w) := OriginalGraphType V E
example : Type (max 1 v w) := RootedTreeType V E
example (vs : V -> Prop) (es : E -> Prop) (fst snd : E -> V) (xs : List V) : OriginalGraphType V E :=
  Build_OriginalGraphType V E vs es fst snd xs
example (g : OriginalGraphType V E) : List V := match g with
  | Build_OriginalGraphType .(V) .(E) _ _ _ _ xs => xs
example (g : OriginalGraphType V E) : OriginalGraphType V E := by
  cases g with | mk vs es fst snd xs => exact Build_OriginalGraphType V E vs es fst snd xs
example (g : OriginalGraphType V E) (h1 : ∀ e, g.original_step e -> g.original_vvalid (g.original_step_fst e))
    (h2 : ∀ e, g.original_step e -> g.original_vvalid (g.original_step_snd e))
    (h3 : ∀ x, g.original_vvalid x -> x ∈ g.original_listV) : OriginalGraphProp V E g :=
  Build_OriginalGraphProp V E g h1 h2 h3
example (g : OriginalGraphType V E) (h : OriginalGraphProp V E g) : OriginalGraphProp V E g := match h with
  | Build_OriginalGraphProp .(V) .(E) .(g) h1 h2 h3 => Build_OriginalGraphProp V E g h1 h2 h3
example (g : OriginalGraphType V E) (h : OriginalGraphProp V E g) := original_step_fst_valid g h
example (g : OriginalGraphType V E) (h : OriginalGraphProp V E g) := original_step_snd_valid g h
example (g : OriginalGraphType V E) (h : OriginalGraphProp V E g) := original_finite_vertices g h
example (g : OriginalGraphType V E) (e : E) (x y : V) (hx : g.original_vvalid x) (hy : g.original_vvalid y)
    (he : g.original_step e) (hxy : (g.original_step_fst e = x ∧ g.original_step_snd e = y) ∨
      (g.original_step_fst e = y ∧ g.original_step_snd e = x)) : original_step_aux g e x y :=
  Build_original_step_aux V E g e x y hx hy he hxy
example (g : OriginalGraphType V E) (e : E) (x y : V) (h : original_step_aux g e x y) : original_step_aux g e x y :=
  match h with
  | Build_original_step_aux .(V) .(E) .(g) .(e) .(x) .(y) hx hy he hxy =>
    Build_original_step_aux V E g e x y hx hy he hxy
example (g : OriginalGraphType V E) (e : E) (x y : V) (h : original_step_aux g e x y) := original_vx g e x y h
example (g : OriginalGraphType V E) (e : E) (x y : V) (h : original_step_aux g e x y) := original_vy g e x y h
example (g : OriginalGraphType V E) (e : E) (x y : V) (h : original_step_aux g e x y) := original_ve g e x y h
example (g : OriginalGraphType V E) (e : E) (x y : V) (h : original_step_aux g e x y) := original_vH g e x y h
example : StepValid (OriginalGraphType V E) V E := inferInstance
example : NoEmptyEdge (OriginalGraphType V E) V E := inferInstance
example : StepUniqueUndirected (OriginalGraphType V E) V E := inferInstance
example : UndirectedGraph (OriginalGraphType V E) V E := inferInstance
example (g : OriginalGraphType V E) : @GraphLib.listV _ _ _ _ _ Original_finitegraph g = g.original_listV := rfl

example (vs : V -> Prop) (r : V) (parent : V -> V) (edge : V -> Option E) (xs : List V) : RootedTreeType V E :=
  Build_RootedTreeType V E vs r parent edge xs
example (rt : RootedTreeType V E) : V := match rt with
  | Build_RootedTreeType .(V) .(E) _ r _ _ _ => r
example (rt : RootedTreeType V E) : rt.(vset) = rt.vset := rfl
example (rt : RootedTreeType V E) : rt.(root) = rt.theroot := rfl
example (rt : RootedTreeType V E) : rt.(parent) = rt.parent := rfl
example (rt : RootedTreeType V E) : rt.(edge) = rt.edge := rfl
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) : RootedTreeProp V E rt := match h with
  | Build_RootedTreeProp .(V) .(E) .(rt) a b c d e f g => Build_RootedTreeProp V E rt a b c d e f g
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := root_no_edge rt h
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := edge_some rt h
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := edge_unique rt h
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := root_valid rt h
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := parent_valid rt h
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := path_exist rt h
example (rt : RootedTreeType V E) (h : RootedTreeProp V E rt) := GraphLib.examples.tarjan.finite_vertices rt h
example (rt : RootedTreeType V E) (e : E) (x y : V) (h : rt_step_aux rt e x y) : rt_step_aux rt e x y :=
  match h with | Build_rt_step_aux .(V) .(E) .(rt) .(e) .(x) .(y) a b c d => Build_rt_step_aux V E rt e x y a b c d
example (rt : RootedTreeType V E) (e : E) (x y : V) (h : rt_step_aux rt e x y) := vx rt e x y h
example (rt : RootedTreeType V E) (e : E) (x y : V) (h : rt_step_aux rt e x y) := vy rt e x y h
example (rt : RootedTreeType V E) (e : E) (x y : V) (h : rt_step_aux rt e x y) := ve rt e x y h
example (rt : RootedTreeType V E) (e : E) (x y : V) (h : rt_step_aux rt e x y) := vp rt e x y h
example : StepValid (RootedTreeType V E) V E := inferInstance
example : NoEmptyEdge (RootedTreeType V E) V E := inferInstance
example : StepUniqueDirected (RootedTreeType V E) V E := inferInstance
example : Forest (RootedTreeType V E) V E := inferInstance
example : RootedTree (RootedTreeType V E) V E := inferInstance
example : SimpleGraph (RootedTreeType V E) V E := inferInstance
example (rt : RootedTreeType V E) : root rt = rt.theroot := rfl
example (rt : RootedTreeType V E) : @GraphLib.listV _ _ _ _ _ RootedTree_finitegraph rt = rt.listV := rfl
example (rt : RootedTreeType V E) (x : V) : rt_vvalid rt x = rt.vset x := rfl
example (rt : RootedTreeType V E) (e : E) : rt_evalid rt e = (∃ x, rt.vset x ∧ rt.edge x = some e) := rfl

variable (g : OriginalGraphType V E) (hg : gvalid g) (rt : RootedTreeType V E) (ht : gvalid rt)
  (fg : FiniteGraph (RootedTreeType V E) V E) (hs : subgraph rt g) (dfn : V -> Nat)
  (hd : dfn_valid rt dfn) (low : V -> Nat)
example : no_cross_edge g rt = (∀ x y, reachable g rt.theroot x -> reachable g rt.theroot y ->
    step g x y -> reachable rt x y ∨ reachable rt y x) := rfl
example : reachable_visited g rt = (∀ x, reachable g rt.theroot x -> vvalid rt x) := rfl
example (x y : V) : step_without_tree g rt x y = (∃ e, step_aux g e x y ∧ ¬evalid rt e) := rfl
example (y w : V) : subtree_step g rt y w = (∃ z, offspring rt y z ∧ step_without_tree g rt z w) := rfl
example (y : V) : low_tree g rt y = Sets.union (offspring rt y) (subtree_step g rt y) := rfl
example (y : V) : is_low_v g rt dfn y = min_value_of_subset Nat.le (low_tree g rt y) dfn := rfl
example : is_low g rt dfn low = (∀ y, vvalid rt y -> is_low_v g rt dfn y (low y)) := rfl
example (y : V) : low_valid_v g rt dfn y low = min_value_of_subset Nat.le
    (Sets.union (min_value_of_subset Nat.le (step rt y) low)
      (min_value_of_subset Nat.le (Sets.union (step_without_tree g rt y) (Sets.singleton y)) dfn))
    (fun x => x) (low y) := rfl
example : low_valid g rt dfn low = (∀ y, vvalid rt y -> low_valid_v g rt dfn y low) := rfl
example : low_valid g rt dfn low -> is_low g rt dfn low := low_valid_implies_is_low g rt ht fg dfn low
example (hn : no_cross_edge g rt) (hl : is_low g rt dfn low) (x y z : V) (e : E) :
    dfn x < low y -> step_aux rt e x y -> reachable_without g e y z -> offspring rt y z :=
  closed_offspring g hg rt ht hs dfn hd low (nocross := hn) (low_valid := hl) x y z e
example (hn : no_cross_edge g rt) (hl : is_low g rt dfn low) (x y : V) (e : E) :
    dfn x < low y -> step_aux rt e x y -> ¬reachable_without g e y x :=
  father_unreachable g hg rt ht hs dfn hd low (nocross := hn) (low_valid := hl) x y e
example (hn : no_cross_edge g rt) (hl : is_low g rt dfn low) (x y : V) (e : E)
    (he : step_aux rt e x y) : is_bridge g e ↔ dfn x < low y :=
  GraphLib.examples.tarjan.tarjan g hg rt ht hs dfn hd low (nocross := hn) (low_valid := hl) x y e he
example (x y : V) (e : E) : reachable rt x y -> ¬evalid rt e -> reachable_without g e x y :=
  tree_path_safe g hg rt ht hs dfn hd x y e
example (x : V) (e : E) : reachable_edge g x e = (∃ u v, step_aux g e u v ∧ reachable g x u) := rfl
example (e : E) : reachable_edge g rt.theroot e -> reachable_visited g rt -> ¬evalid rt e -> ¬is_bridge g e :=
  tarjan_trivial g hg rt ht hs dfn hd e
end GraphLibTests.TarjanContracts
