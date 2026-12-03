import GraphLib.undirected.tree
import Lean

namespace GraphLibTests.TreeAPI
open GraphLib GraphLib.undirected.tree AUXLib MaxMinLib Lean
universe u v w p

section IndexInference
variable {G : Type u} {V : Type v} {E : Type w} {P : Type p}
  [Graph G V E] [GValid G] [Path G V E P]

-- These are deliberately bare calls: an explicit P would hide the regression.
example (g : G) (r x : V) (e : E) : Prop := parent_edge_rel g r x e
example (g : G) (r x : V) (e : E) :
    parent_edge_rel g r x e = parent_edge_rel (P := P) g r x e := rfl
example [Tree G V E P] (g : G) : Prop := tree g
example [Tree G V E P] (g : G) : tree g = tree (P := P) g := rfl
example [Tree G V E P] (g : G) :
    GraphLib.undirected.tree.tree g = tree (P := P) g := rfl

variable {Q : Type (p + 1)} [Path G V E Q] [Tree G V E P] [Tree G V E Q]
example (g : G) : tree (P := P) g = @Tree.tree G V E _ _ P _ _ g := rfl
example (g : G) : tree (P := Q) g = @Tree.tree G V E _ _ Q _ _ g := rfl
example (g : G) (r x : V) (e : E) :
    parent_edge_rel (P := P) g r x e =
      (∃ es w, is_simple_epath (P := P) g r (es ++ [e]) x ∧ step_aux g e w x) := rfl
example (g : G) (r x : V) (e : E) :
    parent_edge_rel (P := Q) g r x e =
      (∃ es w, is_simple_epath (P := Q) g r (es ++ [e]) x ∧ step_aux g e w x) := rfl
example : Nat := by
  let tree := fun n : Nat => n + 1
  exact tree 2
end IndexInference

section TwoPathsOneTree
variable {G : Type u} {V : Type v} {E : Type w} {P Q : Type p}
  [Graph G V E] [GValid G] [Path G V E P] [Path G V E Q] [Tree G V E P]
example (g : G) : tree g = tree (P := P) g := rfl
end TwoPathsOneTree

section NoPathInstance
variable {G V E : Type} [Graph G V E] [GValid G]
set_option linter.unusedVariables false in
example (g : G) (r x : V) (e : E) : True := by
  fail_if_success have : Prop := parent_edge_rel g r x e
  trivial
end NoPathInstance

#check GraphLib.undirected.tree.Tree
#check GraphLib.undirected.tree.Build_Tree
#check GraphLib.undirected.tree.tree
#check GraphLib.undirected.tree.tree_connected
#check GraphLib.undirected.tree.tree_no_curcuit
#check GraphLib.undirected.tree.tree_decide
#check GraphLib.undirected.tree.addEdge_tree_connected
#check GraphLib.undirected.tree.addEdge_tree_no_curcuit
#check GraphLib.undirected.tree.addEdge_tree
#check GraphLib.undirected.tree.deleteLeaf_tree_connected
#check GraphLib.undirected.tree.deleteLeaf_tree_no_curcuit
#check GraphLib.undirected.tree.deleteLeaf_tree
#check GraphLib.undirected.tree.no_self_loop
#check GraphLib.undirected.tree.no_multiple_edge
#check GraphLib.undirected.tree.tree_edge_is_bridge
#check GraphLib.undirected.tree.tree_one_simple_epath
#check GraphLib.undirected.tree.tree_unique_simple_epath
#check GraphLib.undirected.tree.is_leaf
#check GraphLib.undirected.tree.in_epath_evalid
#check GraphLib.undirected.tree.simple_epath_length_bounded
#check GraphLib.undirected.tree.longest_simple_epath_exists
#check GraphLib.undirected.tree.at_least_one_leaf
#check GraphLib.undirected.tree.parent_edge_rel
#check GraphLib.undirected.tree.path_to_endpoint_uses_incident_edge_last
#check GraphLib.undirected.tree.edge_of_vertex_exists
#check GraphLib.undirected.tree.parent_edge_rel_right_unique
#check GraphLib.undirected.tree.parent_edge_prefix_simple
#check GraphLib.undirected.tree.parent_edge_rel_left_unique
#check GraphLib.undirected.tree.parent_edge_rel_of_vertex_in_list
#check GraphLib.undirected.tree.parent_edge_rel_of_edge_in_list
#check GraphLib.undirected.tree.edge_has_parent_vertex
#check GraphLib.undirected.tree.parent_edges_for_vertices
#check GraphLib.undirected.tree.tree_size_formula0
#check GraphLib.undirected.tree.total_weight
#check GraphLib.undirected.tree.is_mst
#check GraphLib.undirected.tree.is_mst_legal
#check GraphLib.undirected.tree.mst_edge_step
#check GraphLib.undirected.tree.tree_size_formula
#check GraphLib.undirected.tree.connected_subgraph_eq
#check GraphLib.undirected.tree.connected_subgraph_eq_refl
#check GraphLib.undirected.tree.connected_subgraph_eq_edge_num_lt_bounded
#check GraphLib.undirected.tree.connected_subgraph_eq_edge_num_gt_bounded
#check GraphLib.undirected.tree.connected_subgraph_eq_exist
#check GraphLib.undirected.tree.spanningtree_exist
#check GraphLib.undirected.tree.connected_have_mst

section Weak
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  {P : Type p} [pa : Path G V E P]
example (g : G) (v : V) : is_leaf g v =
    (∃ u, (∃ e, step_aux g e u v) ∧ ∀ x, (∃ e, step_aux g e x v) -> u = x) := rfl
example (g : G) (r x : V) (e : E) : parent_edge_rel (P := P) g r x e =
    (∃ es w, is_simple_epath (P := P) g r (es ++ [e]) x ∧ step_aux g e w x) := rfl
example (g h : G) : connected_subgraph_eq g h = (gvalid h ∧ connected h ∧ subgraph_vertex_eq h g) := rfl
example (g : G) (hg : gvalid g) (hc : connected g) : connected_subgraph_eq g g :=
  connected_subgraph_eq_refl g (g_valid := hg) (g_connected := hc)
example (g : G) (r : V) (xs : List V) (es : List E) (e : E) :
    Forall2 (parent_edge_rel (P := P) g r) xs es -> e ∈ es ->
    ∃ x, x ∈ xs ∧ parent_edge_rel (P := P) g r x e := parent_edge_rel_of_edge_in_list g r xs es e

example (pred : G -> Prop) (hc : ∀ g, pred g -> connected g)
    (hn : ∀ g, pred g -> ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x)
    (hd : ∀ g, connected g -> (¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x) -> pred g) :
    Tree G V E P := Build_Tree G V E pg gv P pa pred hc hn hd
example (t : Tree G V E P) : G -> Prop :=
  match t with
  | Build_Tree .(G) .(V) .(E) .(pg) .(gv) .(P) .(pa) pred _ _ _ => pred
example (t : Tree G V E P) : Tree G V E P := by
  cases t with
  | mk pred hc hn hd => exact Build_Tree G V E pg gv P pa pred hc hn hd
example [t : Tree G V E P] : tree (P := P) = @Tree.tree G V E pg gv P pa t := rfl
example [Tree G V E P] (g : G) : tree (P := P) g -> connected g := tree_connected g
example [Tree G V E P] (g : G) : tree (P := P) g ->
    ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x := tree_no_curcuit g
example [Tree G V E P] (g : G) : connected g ->
    (¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g x es x) -> tree (P := P) g := tree_decide g
example [SinglePath G V E P pa] [Tree G V E P] (g : G) (ht : tree (P := P) g) (x : V) (e : E) :
    ¬step_aux g e x x := GraphLib.undirected.tree.no_self_loop g (g_tree := ht) x e
example [UndirectedGraph G V E] [SinglePath G V E P pa] [ConcatPath G V E P pa]
    [Tree G V E P] (g : G) (ht : tree (P := P) g) (x y : V) (e1 e2 : E) :
    step_aux g e1 x y -> step_aux g e2 x y -> e1 = e2 :=
  GraphLib.undirected.tree.no_multiple_edge g (g_tree := ht) x y e1 e2
example [EListBijective G V E] (r : G) [EdgeWeight G E] (h : G) :
    total_weight r h = List.foldr Z_op_plus (some 0) ((bijective_listE h).map (weight r)) := rfl
example [EListBijective G V E] [Tree G V E P] (r : G) [EdgeWeight G E] (h : G) :
    is_mst (P := P) r h = min_object_of_subset Z_op_le
      (fun h => gvalid h ∧ tree (P := P) h ∧ subgraph_vertex_eq h r) (total_weight r) h := rfl
example [EListBijective G V E] [Tree G V E P] (r : G) [EdgeWeight G E] (h : G) :
    is_mst (P := P) r h -> gvalid h ∧ tree (P := P) h ∧ subgraph_vertex_eq h r := is_mst_legal r h
example [EListBijective G V E] (g h : G) : connected_subgraph_eq g h -> edge_num h ≥ 0 :=
  connected_subgraph_eq_edge_num_gt_bounded g h
end Weak

section Paths
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  {P : Type p} [pa : Path G V E P] [em : EmptyPath G V E P pa] [si : SinglePath G V E P pa]
  [co : ConcatPath G V E P pa] [Destruct1nPath G V E P pa em si co]
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
example [StepValid G V E] (g : G) (u v : V) (es : List E) (e : E) :
    EP g u es v -> e ∈ es -> evalid g e := in_epath_evalid g u v es e
example [Tree G V E P] (g1 g2 : G) (u v : V) (e : E) (ha : addEdge g1 g2 u v e) :
    tree (P := P) g2 -> ¬∃ x es, es ≠ [] ∧ SEP g1 x es x := deleteLeaf_tree_no_curcuit g1 g2 ha
example [StepValid G V E] [Tree G V E P] (g1 g2 : G) (hg : gvalid g1) (u v : V) (e : E)
    (hu : vvalid g1 u) (ha : addEdge g1 g2 u v e) : tree (P := P) g1 -> connected g2 :=
  addEdge_tree_connected g1 g2 (g_valid1 := hg) (Hu := hu) ha
example [StepUniqueUndirected G V E] (g : G) (hg : gvalid g) (r x y : V) (es : List E) (e : E) :
    SEP g r (es ++ [e]) y -> step_aux g e x y -> SEP g r es x := parent_edge_prefix_simple g (g_valid := hg) r x y es e

variable [StepUniqueUndirected G V E] [UndirectedGraph G V E] [Tree G V E P]
  (g : G) (hg : gvalid g) (ht : tree (P := P) g)
example (x y : V) (e : E) : step_aux g e x y -> ¬reachable_without g e x y :=
  tree_edge_is_bridge g (g_valid := hg) (g_tree := ht) x y e
example (x y : V) (p1 p2 : List E) : SEP g x p1 y -> SEP g x p2 y -> p1 = p2 :=
  tree_one_simple_epath g (g_valid := hg) (g_tree := ht) x y p1 p2
example (x y : V) : vvalid g x -> vvalid g y -> ∃ es, SEP g x es y ∧ ∀ qs, SEP g x qs y -> es = qs :=
  tree_unique_simple_epath g (g_valid := hg) (g_tree := ht) x y
example (r x y : V) (es : List E) (e : E) : SEP g r es x -> e ∈ es -> step_aux g e y x -> ∃ qs, es = qs ++ [e] :=
  path_to_endpoint_uses_incident_edge_last g (g_valid := hg) (g_tree := ht) r x y es e
example (r x : V) : vvalid g r -> vvalid g x -> x ≠ r -> ∃ e, parent_edge_rel (P := P) g r x e :=
  edge_of_vertex_exists g (g_valid := hg) (g_tree := ht) r x
example (r x : V) (e1 e2 : E) : parent_edge_rel (P := P) g r x e1 -> parent_edge_rel (P := P) g r x e2 -> e1 = e2 :=
  parent_edge_rel_right_unique g (g_valid := hg) (g_tree := ht) r x e1 e2
example (r x y : V) (e : E) : parent_edge_rel (P := P) g r x e -> parent_edge_rel (P := P) g r y e -> x = y :=
  parent_edge_rel_left_unique g (g_valid := hg) (g_tree := ht) r x y e
example (r : V) (xs : List V) (es : List E) (x : V) (e : E) :
    Forall2 (parent_edge_rel (P := P) g r) xs es -> x ∈ xs -> parent_edge_rel (P := P) g r x e -> e ∈ es :=
  parent_edge_rel_of_vertex_in_list g (g_valid := hg) (g_tree := ht) r xs es x e
example (r : V) (xs : List V) : vvalid g r -> (r :: xs).Nodup -> (∀ x, x ∈ xs -> vvalid g x) ->
    ∃ es, Forall2 (parent_edge_rel (P := P) g r) xs es ∧ es.Nodup ∧ Zlength es = Zlength xs :=
  parent_edges_for_vertices g (g_valid := hg) (g_tree := ht) r xs
example [StepValid G V E] [NoEmptyEdge G V E] (r : V) (e : E) : vvalid g r -> evalid g e ->
    ∃ x, x ≠ r ∧ vvalid g x ∧ parent_edge_rel (P := P) g r x e := edge_has_parent_vertex g (g_valid := hg) (g_tree := ht) r e
example [StepValid G V E] [NoEmptyEdge G V E] [SimpleGraph G V E] [FiniteGraph G V E] :
    (∃ e, evalid g e) -> ∃ x, is_leaf g x := at_least_one_leaf g (g_valid := hg) (g_tree := ht)
example [StepValid G V E] [NoEmptyEdge G V E] [SimpleGraph G V E] [FiniteGraph G V E] :
    vertex_num g > 0 -> vertex_num g - 1 = edge_num g := tree_size_formula0 g (g_valid := hg) (g_tree := ht)
example [StepValid G V E] [NoEmptyEdge G V E] [SimpleGraph G V E] [addLeafExist G V E] [FiniteGraph G V E] :
    vertex_num g > 0 -> vertex_num g - 1 = edge_num g := tree_size_formula g (g_valid := hg) (g_tree := ht)
example [StepValid G V E] [NoEmptyEdge G V E] [EListBijective G V E] [addEdgeExist G V E] (hc : connected g) :
    ∃ h, gvalid h ∧ tree (P := P) h ∧ subgraph_vertex_eq h g := spanningtree_exist g (g_valid := hg) (g_connected := hc)
example [StepValid G V E] [NoEmptyEdge G V E] [EListBijective G V E] [addEdgeExist G V E]
    [EdgeWeight G E] (hc : connected g) : ∃ h, is_mst (P := P) g h := connected_have_mst g (g_valid := hg) (g_connected := hc)
end Paths

section Bounds
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [StepValid G V E] [NoEmptyEdge G V E] [SimpleGraph G V E]
  {P : Type p} [pa : Path G V E P] [em : EmptyPath G V E P pa] [si : SinglePath G V E P pa]
  [co : ConcatPath G V E P pa] [Destruct1nPath G V E P pa em si co]
  (g : G) (hg : gvalid g) [FiniteGraph G V E]
example (x y : V) (es : List E) : is_simple_epath (P := P) g x es y -> Zlength es ≤ edge_num g :=
  simple_epath_length_bounded g (g_valid := hg) x y es
example : (∃ x, vvalid g x) -> ∃ es, max_object_of_subset Int.le
    (fun es => ∃ x y, is_simple_epath (P := P) g x es y) Zlength es := longest_simple_epath_exists g (g_valid := hg)
end Bounds

section AdditionalWeakContracts
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [StepValid G V E] [UndirectedGraph G V E]
  {P : Type p} [pa : Path G V E P] [em : EmptyPath G V E P pa] [si : SinglePath G V E P pa]
  [co : ConcatPath G V E P pa] [Destruct1nPath G V E P pa em si co] [Tree G V E P]
example (g1 g2 : G) (u v : V) (e : E) (hu : vvalid g1 u) (hv : ¬vvalid g1 v)
    (he : ¬evalid g1 e) (ha : addEdge g1 g2 u v e) : tree (P := P) g1 ->
    ¬∃ x es, es ≠ [] ∧ is_simple_epath (P := P) g2 x es x :=
  addEdge_tree_no_curcuit g1 g2 (Hu := hu) (Hv := hv) (He := he) ha
example (g1 g2 : G) (hg : gvalid g1) (u v : V) (e : E) (hu : vvalid g1 u) (hv : ¬vvalid g1 v)
    (he : ¬evalid g1 e) (ha : addEdge g1 g2 u v e) : tree (P := P) g1 -> tree (P := P) g2 :=
  addEdge_tree g1 g2 (g_valid1 := hg) (Hu := hu) (Hv := hv) (He := he) ha
example [StepUniqueUndirected G V E] (g1 g2 : G) (hg : gvalid g2) (u v : V) (e : E)
    (hv : ¬vvalid g1 v) (he : ¬evalid g1 e) (ha : addEdge g1 g2 u v e) : tree (P := P) g2 -> connected g1 :=
  deleteLeaf_tree_connected g1 g2 (g_valid2 := hg) (Hv := hv) (He := he) ha
example [StepUniqueUndirected G V E] (g1 g2 : G) (hg : gvalid g2) (u v : V) (e : E)
    (hv : ¬vvalid g1 v) (he : ¬evalid g1 e) (ha : addEdge g1 g2 u v e) : tree (P := P) g2 -> tree (P := P) g1 :=
  deleteLeaf_tree g1 g2 (g_valid2 := hg) (Hv := hv) (He := he) ha
end AdditionalWeakContracts

section WeakMST
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [NoEmptyEdge G V E] [StepUniqueUndirected G V E] [UndirectedGraph G V E] [EListBijective G V E]
  {P : Type p} [Path G V E P] [Tree G V E P]
example (r : G) (hg : gvalid r) [EdgeWeight G E] (h : G) (u v : V) (e : E) :
    is_mst (P := P) r h -> evalid h e -> step_aux r e u v -> step_aux h e u v := mst_edge_step r (r_valid := hg) h u v e
end WeakMST

section WeakConnectedBounds
variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E] [GValid G]
  [StepValid G V E] [NoEmptyEdge G V E] [EListBijective G V E]
example (g : G) (hg : gvalid g) (h : G) : connected_subgraph_eq g h -> edge_num h ≤ edge_num g :=
  connected_subgraph_eq_edge_num_lt_bounded g (g_valid := hg) h
example (g : G) (hg : gvalid g) (hc : connected g) :
    ∃ h, min_object_of_subset Int.le (connected_subgraph_eq g) edge_num h :=
  connected_subgraph_eq_exist g (g_valid := hg) (g_connected := hc)
end WeakConnectedBounds

private def binderKinds : Expr -> List BinderInfo
  | .forallE _ _ body k => k :: binderKinds body
  | _ => []
run_cmd do
  let i := BinderInfo.implicit
  let c := BinderInfo.instImplicit
  let e := BinderInfo.default
  let base := [i,i,i,c,c]
  let full := base ++ [c,c,i,c,c,c,c,c,c,e,i,i]
  let groups : List (List Name × List BinderInfo) := [
    ([``Tree], [e,e,e,c,c,e,c]), ([``Build_Tree], List.replicate 11 e),
    ([``tree], base ++ [i,c,c,e]),
    ([``tree_connected, ``tree_no_curcuit], base ++ [i,c,c,e,e]),
    ([``tree_decide], base ++ [i,c,c,e,e,e]),
    ([``addEdge_tree_connected], base ++ [c,i,c,c,e,e,i,i,i,i,i,e,e]),
    ([``addEdge_tree_no_curcuit], base ++ [c,c,i,c,c,c,c,c,c,e,e,i,i,i,i,i,i,e,e]),
    ([``addEdge_tree], base ++ [c,c,i,c,c,c,c,c,c,e,e,i,i,i,i,i,i,i,e,e]),
    ([``deleteLeaf_tree_connected, ``deleteLeaf_tree], base ++ [c,c,c,i,c,c,c,c,c,c,e,e,i,i,i,i,i,i,e,e]),
    ([``deleteLeaf_tree_no_curcuit], base ++ [i,c,c,c,c,c,c,e,e,i,i,i,e,e]),
    ([``GraphLib.undirected.tree.no_self_loop], base ++ [i,c,c,c,e,i,e,e]),
    ([``GraphLib.undirected.tree.no_multiple_edge], base ++ [c,i,c,c,c,c,e,i] ++ List.replicate 6 e),
    ([``tree_edge_is_bridge], full ++ List.replicate 4 e),
    ([``tree_one_simple_epath], full ++ List.replicate 6 e),
    ([``tree_unique_simple_epath], full ++ List.replicate 4 e),
    ([``is_leaf], [i,i,i,c,e,e]),
    ([``in_epath_evalid], base ++ [c,i,c,c,c,c,c,e] ++ List.replicate 6 e),
    ([``simple_epath_length_bounded], base ++ [c,c,c,i,c,c,c,c,c,e,i,c,e,e,e,e]),
    ([``longest_simple_epath_exists], base ++ [c,c,c,i,c,c,c,c,c,e,i,c,e]),
    ([``at_least_one_leaf], base ++ [c,c,c,c,c,i,c,c,c,c,c,c,e,i,i,c,e]),
    ([``parent_edge_rel], base ++ [i,c,e,e,e,e]),
    ([``path_to_endpoint_uses_incident_edge_last], full ++ List.replicate 8 e),
    ([``edge_of_vertex_exists], full ++ List.replicate 5 e),
    ([``parent_edge_rel_right_unique, ``parent_edge_rel_left_unique], full ++ List.replicate 6 e),
    ([``parent_edge_prefix_simple], base ++ [c,i,c,c,c,c,c,e,i] ++ List.replicate 7 e),
    ([``parent_edge_rel_of_vertex_in_list], full ++ List.replicate 8 e),
    ([``parent_edge_rel_of_edge_in_list], base ++ [i,c,e] ++ List.replicate 6 e),
    ([``parent_edges_for_vertices], full ++ List.replicate 5 e),
    ([``edge_has_parent_vertex], base ++ [c,c,c,c,i,c,c,c,c,c,c,e,i,i,e,e,e,e]),
    ([``tree_size_formula0], base ++ [c,c,c,c,c,i,c,c,c,c,c,c,e,i,i,c,e]),
    ([``tree_size_formula], base ++ [c,c,c,c,c,c,i,c,c,c,c,c,c,e,i,i,c,e]),
    ([``total_weight], base ++ [c,e,c,e]),
    ([``is_mst], base ++ [c,i,c,c,e,c,e]),
    ([``is_mst_legal], base ++ [c,i,c,c,e,c,e,e]),
    ([``mst_edge_step], base ++ [c,c,c,c,i,c,c,e,i,c] ++ List.replicate 7 e),
    ([``connected_subgraph_eq], base ++ [e,e]),
    ([``connected_subgraph_eq_refl], base ++ [e,i,i]),
    ([``connected_subgraph_eq_edge_num_lt_bounded], base ++ [c,c,c,e,i,e,e]),
    ([``connected_subgraph_eq_edge_num_gt_bounded], base ++ [c,e,e,e]),
    ([``connected_subgraph_eq_exist], base ++ [c,c,c,e,i,i]),
    ([``spanningtree_exist], base ++ [c,c,c,c,c,i,c,c,c,c,c,c,e,i,i,c]),
    ([``connected_have_mst], base ++ [c,c,c,c,c,i,c,c,c,c,c,c,e,i,i,c,c])]
  unless (groups.flatMap Prod.fst).eraseDups.length == 45 do throwError "expected 45 tree APIs"
  for (names, expected) in groups do
    for name in names do
      let actual := binderKinds (← getConstInfo name).type
      unless actual == expected do throwError "binder mismatch {name}: {repr actual}, expected {repr expected}"
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax}"
  unless isClass (← getEnv) ``Tree do throwError "Tree must remain a class"

example {A : Type u} (f : A -> Option Int) (pred : A -> Prop) (xs : List A) (x : A) :
    x ∈ xs -> pred x -> (∀ y, pred y -> y ∈ xs) -> ∃ m, min_object_of_subset Z_op_le pred f m :=
  Z_op_finite_min f pred xs x
example {A : Type u} {T : Type v} (le : T -> T -> Prop) (pred : A -> Prop) (f : A -> T) (x : A) :
    max_object_of_subset le pred f x = (pred x ∧ ∀ y, pred y -> le (f y) (f x)) := rfl

#print axioms GraphLib.undirected.tree.tree_size_formula0
#print axioms GraphLib.undirected.tree.spanningtree_exist
#print axioms GraphLib.undirected.tree.connected_have_mst
end GraphLibTests.TreeAPI
