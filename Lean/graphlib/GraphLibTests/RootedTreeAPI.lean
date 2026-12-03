import GraphLib.directed.rootedtree
import Lean

namespace GraphLibTests.RootedTreeAPI
open GraphLib GraphLib.directed.rootedtree Lean
universe u v w

#check GraphLib.directed.rootedtree.Forest
#check GraphLib.directed.rootedtree.RootedTree
#check GraphLib.directed.rootedtree.Build_Forest
#check GraphLib.directed.rootedtree.Build_RootedTree
#check GraphLib.directed.rootedtree.father_eunique
#check GraphLib.directed.rootedtree.no_reachable_back_edge
#check GraphLib.directed.rootedtree.root
#check GraphLib.directed.rootedtree.root_is_valid
#check GraphLib.directed.rootedtree.root_is_root
#check GraphLib.directed.rootedtree.offspring
#check GraphLib.directed.rootedtree.nearest_common_ancester
#check GraphLib.directed.rootedtree.brothers
#check GraphLib.directed.rootedtree.isleaf
#check GraphLib.directed.rootedtree.father_vunique
#check GraphLib.directed.rootedtree.real_offspring
#check GraphLib.directed.rootedtree.one_reachable_down_up
#check GraphLib.directed.rootedtree.offspring_one_reachable
#check GraphLib.directed.rootedtree.offspring_partial_order
#check GraphLib.directed.rootedtree.no_edge_refl
#check GraphLib.directed.rootedtree.no_multiple_edge
#check GraphLib.directed.rootedtree.no_self_loop
#check GraphLib.directed.rootedtree.offspring_not_father
#check GraphLib.directed.rootedtree.reachable_without_step_offspring1
#check GraphLib.directed.rootedtree.reachable_without_step_offspring2
#check GraphLib.directed.rootedtree.step_minimal
#check GraphLib.directed.rootedtree.one_reachable_up_down
#check GraphLib.directed.rootedtree.step_subtree_pair
#check GraphLib.directed.rootedtree.nearest_coancester_exist'
#check GraphLib.directed.rootedtree.nearest_coancester_symmetric
#check GraphLib.directed.rootedtree.nearest_common_ancester_unique
#check GraphLib.directed.rootedtree.brothers_sym
#check GraphLib.directed.rootedtree.brothers_not_offspring
#check GraphLib.directed.rootedtree.brother_ancester_relation
#check GraphLib.directed.rootedtree.listV_not_empty
#check GraphLib.directed.rootedtree.num_of_offspring
#check GraphLib.directed.rootedtree.num_of_offspring_nil
#check GraphLib.directed.rootedtree.num_of_offspring_cons_reacheable
#check GraphLib.directed.rootedtree.num_of_offspring_cons_no_reachable
#check GraphLib.directed.rootedtree.num_of_offspring_le_on_step
#check GraphLib.directed.rootedtree.num_of_offspring_lt_on_step
#check GraphLib.directed.rootedtree.num_of_offspring_lt_for_graph
#check GraphLib.directed.rootedtree.non_leaf_has_positive_offspring_num
#check GraphLib.directed.rootedtree.num_of_offspring_is_bounded
#check GraphLib.directed.rootedtree.num_of_offspring_exists
#check GraphLib.directed.rootedtree.parent_relation_is_well_founded
#check GraphLib.directed.rootedtree.rooted_tree_induction_bottom_up
#check GraphLib.directed.rootedtree.rooted_tree_induction_top_down

section Weak
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] {g : G}
example : offspring g = reachable g := rfl
example (x y z : V) : nearest_common_ancester (g := g) x y z =
    (offspring g x y ∧ offspring g x z ∧ ∀ w, offspring g x w -> w ≠ x ->
      ¬(offspring g w y ∧ offspring g w z)) := rfl
example (x y z : V) : brothers (g := g) x y z = (y ≠ z ∧ step g x y ∧ step g x z) := rfl
example (x : V) : isleaf g x = (∀ y, ¬step g x y) := rfl
example (x y z : V) : nearest_common_ancester (g := g) x y z -> nearest_common_ancester (g := g) x z y :=
  nearest_coancester_symmetric x y z
example (x y z : V) : brothers (g := g) x y z -> brothers (g := g) x z y := brothers_sym x y z
example (x y : V) (l : List V) (n m : Nat) : step g x y -> num_of_offspring (g := g) y l n ->
    num_of_offspring (g := g) x l m -> n ≤ m := num_of_offspring_le_on_step x y l n m
example (x y : V) (l : List V) : step g x y -> y ∈ l -> ¬num_of_offspring (g := g) x l 0 :=
  non_leaf_has_positive_offspring_num x y l
example (l : List V) : ∃ bound, ∀ x n, num_of_offspring (g := g) x l n -> n ≤ bound := num_of_offspring_is_bounded l
example (x : V) (l : List V) : ∃ n, num_of_offspring (g := g) x l n := num_of_offspring_exists x l
example (x : V) : num_of_offspring (g := g) x [] 0 := num_of_offspring_nil x
example (x a : V) (l : List V) (n : Nat) : reachable g x a -> num_of_offspring (g := g) x l n ->
    num_of_offspring (g := g) x (a :: l) (n + 1) := num_of_offspring_cons_reacheable x a l n
example (x a : V) (l : List V) (n : Nat) : ¬reachable g x a -> num_of_offspring (g := g) x l n ->
    num_of_offspring (g := g) x (a :: l) n := num_of_offspring_cons_no_reachable x a l n
example {x : V} {l : List V} {n : Nat} (h : num_of_offspring (g := g) x l n) : True := by
  cases h with
  | num_of_offspring_nil => trivial
  | num_of_offspring_cons_reacheable => trivial
  | num_of_offspring_cons_no_reachable => trivial
example {x : V} {l : List V} {n : Nat} (h : num_of_offspring (g := g) x l n) : True :=
  match h with
  | num_of_offspring_nil _ => trivial
  | num_of_offspring_cons_reacheable _ _ _ _ _ _ => trivial
  | num_of_offspring_cons_no_reachable _ _ _ _ _ _ => trivial
end Weak

section Strong
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
  [sv : StepValid G V E] [su : StepUniqueDirected G V E] [fo : Forest G V E] {g : G} {hg : gvalid g}
example (x y z : V) : step g x z -> step g y z -> x = y := father_vunique (gvalid := hg) x y z
example (x y : V) : offspring g x y -> x ≠ y -> ∃ z, step g x z ∧ offspring g z y := real_offspring (gvalid := hg) x y
example (x y z : V) : offspring g x z -> step g y z -> x ≠ z -> offspring g x y := one_reachable_down_up (gvalid := hg) x y z
example (x y z : V) : offspring g x z -> offspring g y z -> offspring g y x ∨ offspring g x y :=
  offspring_one_reachable (gvalid := hg) x y z
example (x y : V) : offspring g x y -> offspring g y x -> x = y := offspring_partial_order (gvalid := hg) x y
example (x y : V) : step g x y -> ¬step g y x := no_edge_refl (gvalid := hg) x y
example (x y : V) (e1 e2 : E) : step_aux g e1 x y -> step_aux g e2 x y -> e1 = e2 :=
  GraphLib.directed.rootedtree.no_multiple_edge (gvalid := hg) x y e1 e2
example (x : V) (e : E) : ¬step_aux g e x x := GraphLib.directed.rootedtree.no_self_loop (gvalid := hg) x e
example (x y : V) : offspring g x y -> ¬step g y x := offspring_not_father (gvalid := hg) x y
example (e : E) (x y z : V) : step_aux g e x y -> offspring g y z -> reachable_without g e y z :=
  reachable_without_step_offspring1 (gvalid := hg) e x y z
example (e : E) (x y z : V) : step_aux g e x y -> offspring g z x -> reachable_without g e z x :=
  reachable_without_step_offspring2 (gvalid := hg) e x y z
example (x y z : V) : step g x y -> offspring g x z -> offspring g z y -> z = x ∨ z = y :=
  step_minimal (gvalid := hg) x y z
example (x y z w : V) : step g x y -> offspring g x z -> x ≠ z -> offspring g z w -> offspring g y w -> offspring g y z :=
  one_reachable_up_down (gvalid := hg) x y z w
example (w x y z : V) : step g z w -> offspring g x w -> step g y x -> offspring g z y -> w = x ∧ y = z :=
  step_subtree_pair (gvalid := hg) w x y z
example (x y z : V) : offspring g x y -> offspring g x z -> ∃ w, nearest_common_ancester (g := g) w y z :=
  nearest_coancester_exist' (gvalid := hg) x y z
example (x1 x2 y z : V) : nearest_common_ancester (g := g) x1 y z -> nearest_common_ancester (g := g) x2 y z -> x1 = x2 :=
  nearest_common_ancester_unique (gvalid := hg) x1 x2 y z
example (x y z : V) : brothers (g := g) z x y -> ¬offspring g x y := brothers_not_offspring (gvalid := hg) x y z
example (x y z : V) : brothers (g := g) x y z -> nearest_common_ancester (g := g) x y z :=
  brother_ancester_relation (gvalid := hg) x y z
example (x y : V) (l : List V) (n m : Nat) : step g x y -> x ∈ l -> num_of_offspring (g := g) y l n ->
    num_of_offspring (g := g) x l m -> n < m := num_of_offspring_lt_on_step (gvalid := hg) x y l n m
example [FiniteGraph G V E] (x y : V) (n m : Nat) : step g x y -> num_of_offspring (g := g) y (listV g) n ->
    num_of_offspring (g := g) x (listV g) m -> n < m := num_of_offspring_lt_for_graph (gvalid := hg) x y n m
example [FiniteGraph G V E] [RootedTree G V E] : listV g ≠ [] := listV_not_empty (gvalid := hg)
example [FiniteGraph G V E] [RootedTree G V E] : WellFounded (fun x y : V => step g y x) :=
  parent_relation_is_well_founded (gvalid := hg)
example [FiniteGraph G V E] [RootedTree G V E] (Q : V -> Prop) :
    (∀ v, (∀ u, step g v u -> Q u) -> Q v) -> ∀ v, Q v := rooted_tree_induction_bottom_up (gvalid := hg) Q
example [RootedTree G V E] (Q : V -> Prop) : Q (root g) ->
    (∀ x, Q x -> ∀ y, step g x y -> Q y) -> ∀ v, vvalid g v -> Q v := rooted_tree_induction_top_down (gvalid := hg) Q

example : Forest G V E := Build_Forest G V E pg gv sv su father_eunique no_reachable_back_edge
example (rt : RootedTree G V E) : RootedTree G V E :=
  Build_RootedTree G V E pg gv sv su fo rt.root rt.root_is_valid rt.root_is_root
example (rt : RootedTree G V E) : G -> V :=
  match rt with | Build_RootedTree .(G) .(V) .(E) .(pg) .(gv) .(sv) .(su) .(fo) r _ _ => r
example (f : Forest G V E) : Nat :=
  match f with | Build_Forest .(G) .(V) .(E) .(pg) .(gv) .(sv) .(su) _ _ => 0
example (rt : RootedTree G V E) : RootedTree G V E := by cases rt; constructor <;> assumption
end Strong

private def binderKinds : Expr -> List BinderInfo
  | .forallE _ _ body kind => kind :: binderKinds body
  | _ => []
run_cmd do
  let i := BinderInfo.implicit
  let c := BinderInfo.instImplicit
  let e := BinderInfo.default
  let weak := [i, i, i, c, i]
  let strong := [i, i, i, c, c, c, c, c, i, i]
  let groups : List (List Name × List BinderInfo) := [
    ([``Forest], [e,e,e,c,c,c,c]), ([``RootedTree], [e,e,e,c,c,c,c,c]),
    ([``Build_Forest], List.replicate 9 e), ([``Build_RootedTree], List.replicate 11 e),
    ([``father_eunique], [i,i,i,c,c,c,c,c] ++ List.replicate 9 e),
    ([``no_reachable_back_edge], [i,i,i,c,c,c,c,c] ++ List.replicate 5 e),
    ([``root], [i,i,i,c,c,c,c,c,c,e]), ([``root_is_valid], [i,i,i,c,c,c,c,c,c,e,e]),
    ([``root_is_root], [i,i,i,c,c,c,c,c,c] ++ List.replicate 4 e),
    ([``offspring], [i,i,i,c,e,e,e]), ([``isleaf], [i,i,i,c,e,e]),
    ([``nearest_common_ancester, ``brothers, ``num_of_offspring], weak ++ List.replicate 3 e),
    ([``father_vunique, ``offspring_one_reachable], strong ++ List.replicate 5 e),
    ([``one_reachable_down_up, ``step_minimal, ``GraphLib.directed.rootedtree.no_multiple_edge,
      ``reachable_without_step_offspring1, ``reachable_without_step_offspring2,
      ``nearest_common_ancester_unique], strong ++ List.replicate 6 e),
    ([``offspring_partial_order, ``real_offspring], strong ++ List.replicate 4 e),
    ([``no_edge_refl, ``offspring_not_father], strong ++ List.replicate 3 e),
    ([``GraphLib.directed.rootedtree.no_self_loop], strong ++ [e,e]),
    ([``one_reachable_up_down], strong ++ List.replicate 9 e),
    ([``step_subtree_pair], strong ++ List.replicate 8 e),
    ([``nearest_coancester_exist'], strong ++ List.replicate 5 e),
    ([``nearest_coancester_symmetric, ``brothers_sym], weak ++ List.replicate 4 e),
    ([``brothers_not_offspring, ``brother_ancester_relation], strong ++ List.replicate 4 e),
    ([``listV_not_empty, ``parent_relation_is_well_founded], strong ++ [c,c]),
    ([``num_of_offspring_nil], weak ++ [e]),
    ([``num_of_offspring_cons_reacheable, ``num_of_offspring_cons_no_reachable], weak ++ List.replicate 6 e),
    ([``num_of_offspring_le_on_step], weak ++ List.replicate 8 e),
    ([``num_of_offspring_lt_on_step], strong ++ List.replicate 9 e),
    ([``num_of_offspring_lt_for_graph], strong ++ [c] ++ List.replicate 7 e),
    ([``non_leaf_has_positive_offspring_num], weak ++ List.replicate 5 e),
    ([``num_of_offspring_is_bounded], weak ++ [e]), ([``num_of_offspring_exists], weak ++ [e,e]),
    ([``rooted_tree_induction_bottom_up], strong ++ [c,c,e,e,e]),
    ([``rooted_tree_induction_top_down], strong ++ [c,e,e,e,e,e])]
  unless (groups.flatMap Prod.fst).eraseDups.length == 47 do throwError "expected 47 root-tree APIs"
  for (names, expected) in groups do
    for name in names do
      unless binderKinds (← getConstInfo name).type == expected do throwError "binder mismatch: {name}"
      for ax in ← collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom {ax}"
  for name in [``Forest, ``RootedTree] do
    unless isClass (← getEnv) name do throwError "class registration missing: {name}"

#print axioms GraphLib.directed.rootedtree.parent_relation_is_well_founded
#print axioms GraphLib.directed.rootedtree.nearest_coancester_exist'
end GraphLibTests.RootedTreeAPI
