import GraphLib.subgraph.subgraph
import Lean

#check GraphLib.subgraph
#check GraphLib.subgraph2
#check GraphLib.subgraph_vertex_eq
#check GraphLib.addEdge
#check GraphLib.addLeafExist
#check GraphLib.addEdgeExist
#check GraphLib.addEdgeGValid
#check GraphLib.sub_step'
#check GraphLib.sub_reachable
#check GraphLib.sub_reachable_tl
#check GraphLib.sub_reachable_without
#check GraphLib.sub_reverse
#check GraphLib.evalid_sub_vvalid1
#check GraphLib.evalid_sub_vvalid2
#check GraphLib.sub_evalid
#check GraphLib.addEdge_subgraph
#check GraphLib.addEdge_new_step_aux
#check GraphLib.addEdge_new_step_uv
#check GraphLib.addEdge_new_step_vu
#check GraphLib.addEdge_new_vertex_is_leaf
#check GraphLib.addEdge_vlist_permutation
#check GraphLib.addEdge_elist_permutation
#check GraphLib.addEdge_valid_epath_old_to_new
#check GraphLib.addEdge_valid_epath_new_to_old
#check GraphLib.addEdge_no_epath_from_new_without_edge
#check GraphLib.addEdge_no_epath_to_new_without_edge
#check GraphLib.addEdge_simple_epath_old_endpoints_not_in_new_edge
#check GraphLib.addEdge_simple_cycle_not_in_new_edge
#check GraphLib.vlist_bijective
#check GraphLib.elist_bijective
#check GraphLib.addEdge2_vvalid_iff
#check GraphLib.addEdge2_evalid_iff
#check GraphLib.addEdge2_old_step
#check GraphLib.addEdge2_new_step_uv
#check GraphLib.addEdge2_new_step_vu
#check GraphLib.addEdge2_keep_step
#check GraphLib.addEdge2_vlist_permutation
#check GraphLib.addEdge2_elist_permutation
#check GraphLib.addEdge2_valid_epath
#check GraphLib.addEdge2_valid_epath_new_to_old
#check GraphLib.addEdge2_edge_not_in_old_path
#check GraphLib.addEdge2_cycle_without_new_edge_simple
#check GraphLib.subgraph2_vertex
#check GraphLib.subgraph2_step_aux
#check GraphLib.Build_subgraph2
#check GraphLib.subgraph_vertex
#check GraphLib.subgraph_step_aux
#check GraphLib.Build_subgraph_vertex_eq
#check GraphLib.addEdge_vvalid
#check GraphLib.addEdge_evalid
#check GraphLib.addEdge_step_aux
#check GraphLib.Build_addEdge
#check GraphLib.addLeaf_valid
#check GraphLib.addEdge_valid
#check GraphLib.addEdge_valid_inv
#check GraphLib.Build_addEdgeExist
#check GraphLib.addEdge_gvalid
#check GraphLib.Build_addEdgeGValid

namespace GraphLibTests.SubgraphAPI
open GraphLib Lean
universe u u1 u2 v w p

section TwoGraphs
variable {G1 : Type u1} {G2 : Type u2} {V : Type v} {E : Type w}
  [pg1 : Graph G1 V E] [pg2 : Graph G2 V E] (g1 : G1) (g2 : G2)

example : subgraph g1 g2 ↔ ∀ x y e, step_aux g1 e x y -> step_aux g2 e x y := Iff.rfl
example : G1 -> G2 -> Prop := @subgraph2 G1 G2 V E pg1 pg2
example : G1 -> G2 -> Prop := @subgraph_vertex_eq G1 G2 V E pg1 pg2
example : G1 -> G2 -> V -> V -> E -> Prop := @addEdge G1 G2 V E pg1 pg2
example : subgraph2 g1 g2 -> ∀ x, vvalid g1 x -> vvalid g2 x := subgraph2_vertex g1 g2
example : subgraph2 g1 g2 -> ∀ x y e, step_aux g1 e x y -> step_aux g2 e x y := subgraph2_step_aux g1 g2
example : subgraph_vertex_eq g1 g2 -> ∀ x, vvalid g1 x ↔ vvalid g2 x := subgraph_vertex g1 g2
example : subgraph_vertex_eq g1 g2 -> ∀ x y e, step_aux g1 e x y -> step_aux g2 e x y := subgraph_step_aux g1 g2
example (u v : V) (e : E) : addEdge g1 g2 u v e -> ∀ x, vvalid g2 x ↔ vvalid g1 x ∨ x = u ∨ x = v :=
  addEdge_vvalid g1 g2 u v e
example (u v : V) (e : E) : addEdge g1 g2 u v e -> ∀ a, evalid g2 a ↔ evalid g1 a ∨ a = e :=
  addEdge_evalid g1 g2 u v e
example (u v : V) (e : E) : addEdge g1 g2 u v e -> ∀ x y a, step_aux g2 a x y ↔
    step_aux g1 a x y ∨ (a = e ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u))) := addEdge_step_aux g1 g2 u v e

example (hv : ∀ x, vvalid g1 x -> vvalid g2 x)
    (hs : ∀ x y e, step_aux g1 e x y -> step_aux g2 e x y) : subgraph2 g1 g2 :=
  Build_subgraph2 G1 G2 V E pg1 pg2 g1 g2 hv hs
example (hv : ∀ x, vvalid g1 x ↔ vvalid g2 x)
    (hs : ∀ x y e, step_aux g1 e x y -> step_aux g2 e x y) : subgraph_vertex_eq g1 g2 :=
  Build_subgraph_vertex_eq G1 G2 V E pg1 pg2 g1 g2 hv hs
example (u v : V) (e : E)
    (hv : ∀ x, vvalid g2 x ↔ vvalid g1 x ∨ x = u ∨ x = v)
    (he : ∀ a, evalid g2 a ↔ evalid g1 a ∨ a = e)
    (hs : ∀ x y a, step_aux g2 a x y ↔ step_aux g1 a x y ∨ (a = e ∧ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)))) :
    addEdge g1 g2 u v e := Build_addEdge G1 G2 V E pg1 pg2 g1 g2 u v e hv he hs
example (h : subgraph2 g1 g2) : subgraph g1 g2 :=
  match h with | Build_subgraph2 _ _ _ _ _ _ _ _ _ hs => hs
example (h : subgraph_vertex_eq g1 g2) : subgraph g1 g2 :=
  match h with | Build_subgraph_vertex_eq _ _ _ _ _ _ _ _ _ hs => hs
example (u v : V) (e : E) (h : addEdge g1 g2 u v e) : subgraph g1 g2 :=
  match h with | Build_addEdge _ _ _ _ _ _ _ _ _ _ _ _ _ hs => fun x y a hx => (hs x y a).mpr (Or.inl hx)
example (h : subgraph2 g1 g2) : subgraph g1 g2 := by cases h with | mk _ hs => exact hs

example : subgraph g1 g2 -> ∀ x y, step g1 x y -> step g2 x y := @sub_step' G1 G2 V E pg1 pg2 g1 g2

variable [gv1 : GValid G1] [gv2 : GValid G2] [sv1 : StepValid G1 V E] [sv2 : StepValid G2 V E]
  (hg1 : gvalid g1) (hg2 : gvalid g2) (sub : subgraph g1 g2)
example : ∀ x y, reachable g1 x y -> reachable g2 x y :=
  @sub_reachable G1 G2 V E pg1 pg2 gv1 gv2 sv1 sv2 g1 g2 hg1 sub
example : ∀ P x y, reachable_tl P g1 x y -> reachable_tl P g2 x y :=
  @sub_reachable_tl G1 G2 V E pg1 pg2 gv1 gv2 sv1 sv2 g1 g2 hg1 sub
example : ∀ e x y, reachable_without g1 e x y -> reachable_without g2 e x y :=
  @sub_reachable_without G1 G2 V E pg1 pg2 gv1 gv2 sv1 sv2 g1 g2 hg1 sub

variable [ne : NoEmptyEdge G1 V E] [su : StepUniqueUndirected G2 V E]
example : ∀ x y e, step_aux g2 e x y -> evalid g1 e -> step_aux g1 e x y ∨ step_aux g1 e y x :=
  @sub_reverse G1 G2 V E pg1 pg2 gv1 gv2 g1 g2 hg1 hg2 sub ne su
example : ∀ u v e, step_aux g2 e u v -> evalid g1 e -> vvalid g1 v :=
  @evalid_sub_vvalid1 G1 G2 V E pg1 pg2 gv1 gv2 sv1 g1 g2 hg1 hg2 sub ne su
example : ∀ u v e, step_aux g2 e u v -> evalid g1 e -> vvalid g1 u :=
  @evalid_sub_vvalid2 G1 G2 V E pg1 pg2 gv1 gv2 sv1 g1 g2 hg1 hg2 sub ne su
example : ∀ e, evalid g1 e -> evalid g2 e := @sub_evalid G1 G2 V E pg1 pg2 gv1 gv2 sv2 g1 g2 hg1 sub ne
end TwoGraphs

section OneGraph
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] (g1 g2 : G) (u v : V) (e : E)

example : addEdge g1 g2 u v e -> subgraph g1 g2 := @addEdge_subgraph G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ x y a, step_aux g2 a x y -> a ≠ e -> step_aux g1 a x y :=
  @addEdge_new_step_aux G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> step_aux g2 e u v := @addEdge_new_step_uv G V E pg g1 g2 u v e
example : vvalid g1 u -> ¬vvalid g1 v -> addEdge g1 g2 u v e -> ∀ l1 l2 : List V,
    l1.Nodup -> (∀ x, x ∈ l1 ↔ vvalid g1 x) -> l2.Nodup -> (∀ x, x ∈ l2 ↔ vvalid g2 x) -> l2.Perm (v :: l1) :=
  @addEdge_vlist_permutation G V E pg g1 g2 u v e
example : ¬evalid g1 e -> addEdge g1 g2 u v e -> ∀ l1 l2 : List E,
    l1.Nodup -> (∀ x, x ∈ l1 ↔ evalid g1 x) -> l2.Nodup -> (∀ x, x ∈ l2 ↔ evalid g2 x) -> l2.Perm (e :: l1) :=
  @addEdge_elist_permutation G V E pg g1 g2 u v e
example : vvalid g1 u -> vvalid g1 v -> addEdge g1 g2 u v e -> ∀ x, vvalid g2 x ↔ vvalid g1 x :=
  @addEdge2_vvalid_iff G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ a, evalid g2 a ↔ evalid g1 a ∨ a = e :=
  @addEdge2_evalid_iff G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ x y a, step_aux g1 a x y -> step_aux g2 a x y :=
  @addEdge2_old_step G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> step_aux g2 e u v := @addEdge2_new_step_uv G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> step_aux g2 e v u := @addEdge2_new_step_vu G V E pg g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ x y a, step_aux g2 a x y -> a ≠ e -> step_aux g1 a x y :=
  @addEdge2_keep_step G V E pg g1 g2 u v e

variable [gv : GValid G] [sv : StepValid G V E] [ug : UndirectedGraph G V E]
example : addEdge g1 g2 u v e -> step_aux g2 e v u := @addEdge_new_step_vu G V E pg gv ug g1 g2 u v e
example : ¬vvalid g1 v -> addEdge g1 g2 u v e ->
    ∃ x, (∃ a, step_aux g2 a x v) ∧ ∀ y, (∃ a, step_aux g2 a y v) -> x = y :=
  @addEdge_new_vertex_is_leaf G V E pg gv sv g1 g2 u v e

variable {P : Type p} [pa : Path G V E P] [ep : EmptyPath G V E P pa] [sp : SinglePath G V E P pa]
  [cp : ConcatPath G V E P pa] [dp : Destruct1nPath G V E P pa ep sp cp]
local notation "EP" => valid_epath (P := P)
local notation "SEP" => is_simple_epath (P := P)
example : addEdge g1 g2 u v e -> ∀ x p y, EP g1 x p y -> EP g2 x p y :=
  @addEdge_valid_epath_old_to_new G V E pg gv P pa ep sp cp dp g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ x p y, EP g2 x p y -> e ∉ p -> EP g1 x p y :=
  @addEdge_valid_epath_new_to_old G V E pg gv P pa ep sp cp dp g1 g2 u v e
example : ¬vvalid g1 v -> addEdge g1 g2 u v e -> ∀ p x, EP g2 v p x -> e ∉ p -> x = v :=
  @addEdge_no_epath_from_new_without_edge G V E pg gv sv P pa ep sp cp dp g1 g2 u v e
example : ¬vvalid g1 v -> addEdge g1 g2 u v e -> ∀ x p, EP g2 x p v -> e ∉ p -> x = v :=
  @addEdge_no_epath_to_new_without_edge G V E pg gv sv ug P pa ep sp cp dp g1 g2 u v e
example : ¬vvalid g1 v -> ¬evalid g1 e -> addEdge g1 g2 u v e ->
    ∀ x p y, x ≠ v -> y ≠ v -> SEP g2 x p y -> e ∉ p :=
  @addEdge_simple_epath_old_endpoints_not_in_new_edge G V E pg gv sv ug P pa ep sp cp dp g1 g2 u v e
example : vvalid g1 u -> ¬vvalid g1 v -> ¬evalid g1 e -> addEdge g1 g2 u v e ->
    ∀ x p, SEP g2 x p x -> e ∉ p :=
  @addEdge_simple_cycle_not_in_new_edge G V E pg gv sv ug P pa ep sp cp dp g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ p x y, EP g1 x p y -> EP g2 x p y :=
  @addEdge2_valid_epath G V E pg gv P pa ep sp cp dp g1 g2 u v e
example : addEdge g1 g2 u v e -> ∀ p x y, EP g2 x p y -> e ∉ p -> EP g1 x p y :=
  @addEdge2_valid_epath_new_to_old G V E pg gv P pa ep sp cp dp g1 g2 u v e
example : ¬evalid g1 e -> ∀ p x y, EP g1 x p y -> e ∉ p :=
  @addEdge2_edge_not_in_old_path G V E pg gv sv P pa ep sp cp dp g1 e
variable [su : StepUniqueUndirected G V E] (hg2 : gvalid g2)
example : ¬evalid g1 e -> addEdge g1 g2 u v e -> ∀ z p, SEP g2 z p z -> e ∈ p ->
    ∃ q, SEP g1 u q v ∧ ∀ a, a ∈ q ↔ a ∈ p ∧ a ≠ e :=
  @addEdge2_cycle_without_new_edge_simple G V E pg gv su ug P pa ep sp cp dp g1 g2 hg2 u v e

variable [fg : FiniteGraph G V E] [ne : NoEmptyEdge G V E] [sg : SimpleGraph G V E] (hg1 : gvalid g1)
noncomputable example : VListBijective G V E := @vlist_bijective G V E pg gv fg
noncomputable example : EListBijective G V E := @elist_bijective G V E pg gv sv ne fg sg
noncomputable example : VListBijective G V E := inferInstance
noncomputable example : EListBijective G V E := inferInstance
example : vvalid g1 u -> vvalid g1 v -> addEdge g1 g2 u v e ->
    (bijective_listV (h := @vlist_bijective G V E pg gv fg) g2).Perm
      (bijective_listV (h := @vlist_bijective G V E pg gv fg) g1) :=
  @addEdge2_vlist_permutation G V E pg gv fg g1 g2 hg1 hg2 u v e
example : ¬evalid g1 e -> addEdge g1 g2 u v e ->
    (bijective_listE (h := @elist_bijective G V E pg gv sv ne fg sg) g2).Perm
      (e :: bijective_listE (h := @elist_bijective G V E pg gv sv ne fg sg) g1) :=
  @addEdge2_elist_permutation G V E pg gv sv ne fg sg g1 g2 hg1 hg2 u v e
end OneGraph

section ClassContracts
variable {G : Type u} {V : Type v} {E : Type w} [pg : Graph G V E] [gv : GValid G]
example : Prop := addLeafExist G V E
example : Prop := addEdgeExist G V E
example : Prop := addEdgeGValid G V E
example : addLeafExist G V E -> ∀ (g : G) (u v : V) (e : E), gvalid g -> step_aux g e u v ->
    (∀ w, (∃ a, step_aux g a w v) -> u = w) ->
    ∃ h : G, gvalid h ∧ (vvalid h u ∧ ¬vvalid h v ∧ ¬evalid h e) ∧ addEdge h g u v e :=
  @addLeaf_valid G V E pg gv
example : addEdgeExist G V E -> ∀ (g : G) (u v : V) (e : E), gvalid g -> vvalid g u -> vvalid g v -> ¬evalid g e ->
    ∃ h : G, gvalid h ∧ addEdge g h u v e := @addEdge_valid G V E pg gv
example : addEdgeExist G V E -> ∀ (g : G) (u v : V) (e : E), gvalid g -> vvalid g u -> vvalid g v -> evalid g e ->
    step_aux g e u v -> ∃ h : G, gvalid h ∧ addEdge h g u v e ∧ (vvalid h u ∧ vvalid h v ∧ ¬evalid h e) :=
  @addEdge_valid_inv G V E pg gv
example : addEdgeGValid G V E -> ∀ (g h : G) (u v : V) (e : E), gvalid g -> addEdge g h u v e -> gvalid h :=
  @addEdge_gvalid G V E pg gv
example (h : addEdgeExist G V E) : addEdgeExist G V E :=
  match h with | Build_addEdgeExist _ _ _ _ _ a b => Build_addEdgeExist G V E pg gv a b
example (h : addEdgeGValid G V E) : addEdgeGValid G V E :=
  match h with | Build_addEdgeGValid _ _ _ _ _ a => Build_addEdgeGValid G V E pg gv a
example [h : addLeafExist G V E] (g : G) (u v : V) (e : E) (hg : gvalid g) (hs : step_aux g e u v)
    (hl : ∀ w, (∃ a, step_aux g a w v) -> u = w) :
    ∃ h : G, gvalid h ∧ (vvalid h u ∧ ¬vvalid h v ∧ ¬evalid h e) ∧ addEdge h g u v e :=
  addLeaf_valid g u v e hg hs hl
end ClassContracts

private def binderKinds : Expr -> List BinderInfo
  | .forallE _ _ body bi => bi :: binderKinds body
  | _ => []

run_cmd do
  let i := BinderInfo.implicit
  let c := BinderInfo.instImplicit
  let e := BinderInfo.default
  let one := [i, i, i, c]
  let two := [i, i, i, i, c, c]
  let paths := one ++ [c, i, c, c, c, c, c]
  let groups : List (List Name × List BinderInfo) := [
    ([``GraphLib.subgraph, ``GraphLib.subgraph2, ``GraphLib.subgraph_vertex_eq], two ++ [e, e]),
    ([``GraphLib.addEdge], two ++ List.replicate 5 e),
    ([``GraphLib.addLeafExist, ``GraphLib.addEdgeExist, ``GraphLib.addEdgeGValid], [e, e, e, c, c]),
    ([``GraphLib.sub_step'], two ++ List.replicate 6 e),
    ([``GraphLib.sub_reachable], two ++ [c, c, c, c, e, e, i] ++ List.replicate 4 e),
    ([``GraphLib.sub_reachable_tl, ``GraphLib.sub_reachable_without], two ++ [c, c, c, c, e, e, i] ++ List.replicate 5 e),
    ([``GraphLib.sub_reverse], two ++ [c, c, e, e, i, i, e, c, c] ++ List.replicate 5 e),
    ([``GraphLib.evalid_sub_vvalid1, ``GraphLib.evalid_sub_vvalid2], two ++ [c, c, c, e, e, i, i, e, c, c] ++ List.replicate 5 e),
    ([``GraphLib.sub_evalid], two ++ [c, c, c, e, e, i, e, c, e, e]),
    ([``GraphLib.addEdge_subgraph, ``GraphLib.addEdge_new_step_uv, ``GraphLib.addEdge2_new_step_uv,
      ``GraphLib.addEdge2_new_step_vu], one ++ List.replicate 6 e),
    ([``GraphLib.addEdge_new_step_aux, ``GraphLib.addEdge2_keep_step], one ++ List.replicate 11 e),
    ([``GraphLib.addEdge_new_step_vu], one ++ [c, c] ++ List.replicate 6 e),
    ([``GraphLib.addEdge_new_vertex_is_leaf], one ++ [c, c] ++ List.replicate 7 e),
    ([``GraphLib.addEdge_vlist_permutation], one ++ List.replicate 14 e),
    ([``GraphLib.addEdge_elist_permutation], one ++ List.replicate 13 e),
    ([``GraphLib.addEdge_valid_epath_old_to_new, ``GraphLib.addEdge2_valid_epath], paths ++ List.replicate 10 e),
    ([``GraphLib.addEdge_valid_epath_new_to_old, ``GraphLib.addEdge2_valid_epath_new_to_old], paths ++ List.replicate 11 e),
    ([``GraphLib.addEdge_no_epath_from_new_without_edge], one ++ [c, c, i, c, c, c, c, c] ++ List.replicate 11 e),
    ([``GraphLib.addEdge_no_epath_to_new_without_edge], one ++ [c, c, c, i, c, c, c, c, c] ++ List.replicate 11 e),
    ([``GraphLib.addEdge_simple_epath_old_endpoints_not_in_new_edge], one ++ [c, c, c, i, c, c, c, c, c] ++ List.replicate 14 e),
    ([``GraphLib.addEdge_simple_cycle_not_in_new_edge], one ++ [c, c, c, i, c, c, c, c, c] ++ List.replicate 12 e),
    ([``GraphLib.vlist_bijective], one ++ [c, c]),
    ([``GraphLib.elist_bijective], one ++ [c, c, c, c, c]),
    ([``GraphLib.addEdge2_vvalid_iff], one ++ List.replicate 9 e),
    ([``GraphLib.addEdge2_evalid_iff], one ++ List.replicate 7 e),
    ([``GraphLib.addEdge2_old_step], one ++ List.replicate 10 e),
    ([``GraphLib.addEdge2_vlist_permutation], one ++ [c, c, e, e, i, i] ++ List.replicate 6 e),
    ([``GraphLib.addEdge2_elist_permutation], one ++ [c, c, c, c, c, e, e, i, i] ++ List.replicate 5 e),
    ([``GraphLib.addEdge2_edge_not_in_old_path], one ++ [c, c, i, c, c, c, c, c] ++ List.replicate 7 e),
    ([``GraphLib.addEdge2_cycle_without_new_edge_simple], one ++ [c, c, c, i, c, c, c, c, c, e, e, i] ++ List.replicate 9 e),
    ([``GraphLib.subgraph2_vertex], two ++ List.replicate 5 e),
    ([``GraphLib.subgraph2_step_aux, ``GraphLib.subgraph_step_aux], two ++ List.replicate 7 e),
    ([``GraphLib.subgraph_vertex], two ++ List.replicate 4 e),
    ([``GraphLib.addEdge_vvalid, ``GraphLib.addEdge_evalid], two ++ List.replicate 7 e),
    ([``GraphLib.addEdge_step_aux], two ++ List.replicate 9 e),
    ([``GraphLib.addLeaf_valid, ``GraphLib.addEdge_gvalid], one ++ [c, c] ++ List.replicate 7 e),
    ([``GraphLib.addEdge_valid], one ++ [c, c] ++ List.replicate 8 e),
    ([``GraphLib.addEdge_valid_inv], one ++ [c, c] ++ List.replicate 9 e),
    ([``GraphLib.Build_subgraph2, ``GraphLib.Build_subgraph_vertex_eq], List.replicate 10 e),
    ([``GraphLib.Build_addEdge], List.replicate 14 e),
    ([``GraphLib.Build_addEdgeExist], List.replicate 7 e),
    ([``GraphLib.Build_addEdgeGValid], List.replicate 6 e)]
  let names := groups.flatMap Prod.fst
  unless names.length == 58 && names.eraseDups.length == 58 do throwError "expected 58 distinct subgraph contracts"
  for (names, expected) in groups do
    for name in names do
      let ci <- getConstInfo name
      unless binderKinds ci.type == expected do
        throwError "subgraph binder contract changed: {name}: {repr (binderKinds ci.type)}"
      for ax in <- collectAxioms name do
        unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do throwError "unexpected axiom: {ax} in {name}"
  for name in [``GraphLib.vlist_bijective, ``GraphLib.elist_bijective] do
    unless (← getConstInfo name) matches .opaqueInfo _ do throwError "source Qed instance must remain opaque: {name}"
  for (name, expected) in [(``GraphLib.vlist_bijective, 1000), (``GraphLib.elist_bijective, 900)] do
    let priority ← Elab.Command.liftCoreM (Meta.getInstancePriority? name)
    let kind ← Elab.Command.liftCoreM (Meta.getInstanceAttrKind? name)
    unless priority == some expected && kind == some .global do
      throwError "subgraph global instance priority changed: {name}"
  for name in [``GraphLib.addLeafExist, ``GraphLib.addEdgeExist, ``GraphLib.addEdgeGValid] do
    unless isClass (← getEnv) name do throwError "missing class registration: {name}"

#print axioms GraphLib.sub_reachable
#print axioms GraphLib.addEdge_simple_cycle_not_in_new_edge
#print axioms GraphLib.addEdge2_cycle_without_new_edge_simple
#print axioms GraphLib.vlist_bijective
#print axioms GraphLib.elist_bijective

end GraphLibTests.SubgraphAPI
