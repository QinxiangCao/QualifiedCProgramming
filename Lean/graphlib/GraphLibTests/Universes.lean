import GraphLib

open GraphLib

universe u v w

noncomputable section

example : GValid Type := ⟨fun _ => True⟩

example (l : List Type) (A : Type) :
    A ∈ valid_NoDup_list (fun _ => True) l ↔ A ∈ l ∧ True :=
  valid_NoDup_list_spec _ l A

example (l : List Type) : (valid_NoDup_list (fun _ => True) l).Nodup :=
  valid_NoDup_list_NoDup _ l

-- Distinct arbitrary universe parameters catch both Type-0 narrowing and
-- accidental equality constraints between the graph, vertex, and edge carriers.
section Basic

variable {G : Type u} {V : Type v} {E : Type w}
variable [pg : Graph G V E] [gv : GValid G]

example (h : Graph G V E) : Graph G V E :=
  match h with
  | Build_Graph _ _ _ vv ev st => Build_Graph G V E vv ev st

example [StepValid G V E] : StepValid G V E :=
  Build_StepValid G V E pg gv step_vvalid1 step_vvalid2 step_evalid
example [NoEmptyEdge G V E] : NoEmptyEdge G V E :=
  Build_NoEmptyEdge G V E pg gv no_empty_edge
example [UndirectedGraph G V E] : UndirectedGraph G V E :=
  Build_UndirectedGraph G V E pg gv step_sym
example [StepUniqueDirected G V E] : StepUniqueDirected G V E :=
  Build_StepUniqueDirected G V E pg gv step_aux_unique
example [StepUniqueUndirected G V E] : StepUniqueUndirected G V E :=
  Build_StepUniqueUndirected G V E pg gv step_aux_unique_undirected
example [SimpleGraph G V E] : SimpleGraph G V E :=
  Build_SimpleGraph G V E pg gv no_multiple_edge no_self_loop
example [FiniteGraph G V E] : FiniteGraph G V E :=
  Build_FiniteGraph G V E pg gv listV finite_vertices
example [VListBijective G V E] : VListBijective G V E :=
  Build_VListBijective G V E pg gv bijective_listV bijective_listV_NoDup bijective_vertices
example [FiniteEGraph G V E] : FiniteEGraph G V E :=
  Build_FiniteEGraph G V E pg gv listE finite_edges
example [EListBijective G V E] : EListBijective G V E :=
  Build_EListBijective G V E pg gv bijective_listE bijective_listE_NoDup bijective_edges

example (h : StepValid G V E) : True :=
  match h with | Build_StepValid _ _ _ _ _ _ _ _ => True.intro
example (h : NoEmptyEdge G V E) : True :=
  match h with | Build_NoEmptyEdge _ _ _ _ _ _ => True.intro
example (h : UndirectedGraph G V E) : True :=
  match h with | Build_UndirectedGraph _ _ _ _ _ _ => True.intro
example (h : StepUniqueDirected G V E) : True :=
  match h with | Build_StepUniqueDirected _ _ _ _ _ _ => True.intro
example (h : StepUniqueUndirected G V E) : True :=
  match h with | Build_StepUniqueUndirected _ _ _ _ _ _ => True.intro
example (h : SimpleGraph G V E) : True :=
  match h with | Build_SimpleGraph _ _ _ _ _ _ _ => True.intro
example (h : FiniteGraph G V E) : G -> List V :=
  match h with | Build_FiniteGraph _ _ _ _ _ vs _ => vs
example (h : VListBijective G V E) : G -> List V :=
  match h with | Build_VListBijective _ _ _ _ _ vs _ _ => vs
example (h : FiniteEGraph G V E) : G -> List E :=
  match h with | Build_FiniteEGraph _ _ _ _ _ es _ => es
example (h : EListBijective G V E) : G -> List E :=
  match h with | Build_EListBijective _ _ _ _ _ es _ _ => es

example (h : StepValid G V E) (g : G) (e : E) (x y : V)
    (hs : step_aux g e x y) : vvalid g x := by
  cases h with
  | mk hv _ _ => exact hv g e x y hs

example [FiniteGraph G V E] : VListBijective G V E :=
  finite_graph_vlist_bijective G V E
example [FiniteEGraph G V E] : EListBijective G V E :=
  finite_egraph_elist_bijective G V E
example [StepValid G V E] [NoEmptyEdge G V E] [SimpleGraph G V E]
    [FiniteGraph G V E] : FiniteEGraph G V E := finite_graph_finite_egraph G V E

example [FiniteGraph G V E] (g : G) : List V := cleaned_listV g
example [FiniteEGraph G V E] (g : G) : List E := cleaned_listE g
example [FiniteGraph G V E] (g : G) : List E := listE_from_finite_graph g
example [VListBijective G V E] (g : G) : Int := vertex_num g
example [EListBijective G V E] (g : G) : Int := edge_num g

example [SimpleGraph G V E] (g : G) (x y : V) (e : E)
    (hg : gvalid g) (hs : step_aux g e x y) : e ∈ edge_between_list g x y :=
  edge_between_list_intro g x y e hg hs
example [SimpleGraph G V E] (g : G) (vl : List V) (x y : V) (e : E)
    (hg : gvalid g) (hx : x ∈ vl) (hy : y ∈ vl) (hs : step_aux g e x y) :
    e ∈ raw_listE_from_vlist g vl := raw_listE_from_vlist_intro g vl x y e hg hx hy hs

example (g : G) (x y : V) (e : E) (h : step_aux g e x y) : step g x y :=
  step_trivial x y e h
example [StepValid G V E] (g : G) (x y : V) (h : step g x y) : vvalid g x ∧ vvalid g y :=
  step_vvalid x y h
example (g : G) (e : E) (x y : V) : step_without g e x y ↔
    ∃ e0, step_aux g e0 x y ∧ e ≠ e0 := Iff.rfl
example (g : G) (P : V -> Prop) (x y : V) : step_tl P g x y ↔ step g x y ∧ P y := Iff.rfl
example [UndirectedGraph G V E] (g : G) (es : E -> Prop) (x y : V)
    (h : step_in_eset g es x y) : step_in_eset g es y x := step_in_eset_sym es x y h

end Basic

example {G : Type u} {V : Type v} {E : Type w} [Graph G V E] (g : G) (x y : V) :
    ¬step_in_eset g Sets.empty x y := step_in_eset_emptyset x y

-- Reachability must preserve all three independent carrier universes.
section Reachability

variable {G : Type u} {V : Type v} {E : Type w} [Graph G V E]

example (g : G) (x y z : V) (hxy : step g x y) (hyz : step g y z) : reachable g x z := by
  transitivity_1n y
  · exact hxy
  · exact step_rt g y z hyz

example [GValid G] [StepValid G V E] (g : G) (x y : V)
    (hne : x ≠ y) (h : reachable g x y) : vvalid g x ∧ vvalid g y :=
  reachable_vvalid x y hne h

example (g : G) (dfn : V -> Nat) (n m : Nat) (x y : V)
    (hn : n ≥ m) (h : reachable_dfn_gt dfn n g x y) : reachable_dfn_gt dfn m g x y :=
  reachable_gt_mono g n m x y hn h

example [GValid G] [UndirectedGraph G V E] (g : G) (es : E -> Prop) (x y : V)
    (h : reachable_in_eset g es x y) : reachable_in_eset g es y x :=
  reachable_in_eset_sym es x y h

end Reachability

-- Every formerly restricted declaration must accept the same independent G/V/E.
section FormerUniverseGaps

variable {G : Type u} {V : Type v} {E : Type w}

example := @reachable G V E
example := @connected G V E
example := @step_rt G V E
example := @reachable_vvalid G V E
example := @step_reachable_reachable G V E
example := @reachable_step_reachable G V E
example := @reachable_trans G V E
example := @reachable_step_not_reachable G V E
example := @reachable_1n G V E
example := @reachable_without G V E
example := @is_bridge G V E
example := @step_without_rt G V E
example := @reachable_tl G V E
example := @step_tl_rt G V E
example := @reachable_gt_reachable G V E
example := @reachable_dfn_gt G V E
example := @reachable_gt_mono G V E
example := @reachable_in_eset G V E
example := @step_in_eset_emptyset G V E
example := @reachable_in_eset_emptyset G V E
example := @step_in_eset_rt G V E
example := @reachable_in_eset_weaken G V E
example := @reachable_in_eset_sym G V E
example := @reachable_in_eset_trans G V E

end FormerUniverseGaps

example [Graph Unit Type Unit] (A : Type) : reachable () A A := ⟨0, rfl⟩

example [Graph Unit Type Type] (A B : Type)
    (h : reachable_in_eset () Sets.empty A B) : A = B := reachable_in_eset_emptyset A B h
