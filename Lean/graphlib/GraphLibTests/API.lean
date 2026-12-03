import GraphLib

-- graph_basic
#check GraphLib.Graph
#check GraphLib.GValid
#check GraphLib.StepValid
#check GraphLib.NoEmptyEdge
#check GraphLib.UndirectedGraph
#check GraphLib.StepUniqueDirected
#check GraphLib.StepUniqueUndirected
#check GraphLib.SimpleGraph
#check GraphLib.FiniteGraph
#check GraphLib.valid_NoDup_list
#check GraphLib.valid_NoDup_list_NoDup
#check GraphLib.valid_NoDup_list_spec
#check GraphLib.VListBijective
#check GraphLib.cleaned_listV
#check GraphLib.finite_graph_vlist_bijective
#check GraphLib.FiniteEGraph
#check GraphLib.EListBijective
#check GraphLib.cleaned_listE
#check GraphLib.finite_egraph_elist_bijective
#check GraphLib.edge_between_list
#check GraphLib.raw_listE_from_vlist
#check GraphLib.edge_between_list_intro
#check GraphLib.raw_listE_from_vlist_intro
#check GraphLib.listE_from_finite_graph
#check GraphLib.finite_graph_finite_egraph
#check GraphLib.vertex_num
#check GraphLib.edge_num

-- reachable_basic
#check GraphLib.step
#check GraphLib.reachable
#check GraphLib.connected
#check GraphLib.step_trivial
#check GraphLib.step_rt
#check GraphLib.step_vvalid
#check GraphLib.reachable_vvalid
#check GraphLib.step_reachable_reachable
#check GraphLib.reachable_step_reachable
#check GraphLib.reachable_trans
#check GraphLib.reachable_step_not_reachable
#check GraphLib.reachable_1n

-- reachable_restricted
#check GraphLib.step_without
#check GraphLib.reachable_without
#check GraphLib.is_bridge
#check GraphLib.step_without_rt
#check GraphLib.step_tl
#check GraphLib.reachable_tl
#check GraphLib.step_tl_rt
#check GraphLib.reachable_gt_reachable
#check GraphLib.reachable_dfn_gt
#check GraphLib.reachable_gt_mono
#check GraphLib.step_in_eset
#check GraphLib.reachable_in_eset
#check GraphLib.step_in_eset_emptyset
#check GraphLib.reachable_in_eset_emptyset
#check GraphLib.step_in_eset_rt
#check GraphLib.reachable_in_eset_weaken
#check GraphLib.step_in_eset_sym
#check GraphLib.reachable_in_eset_sym
#check GraphLib.reachable_in_eset_trans

-- projections
#check GraphLib.vvalid
#check GraphLib.evalid
#check GraphLib.step_aux
#check GraphLib.gvalid
#check GraphLib.step_vvalid1
#check GraphLib.step_vvalid2
#check GraphLib.step_evalid
#check GraphLib.no_empty_edge
#check GraphLib.step_sym
#check GraphLib.step_aux_unique
#check GraphLib.step_aux_unique_undirected
#check GraphLib.no_multiple_edge
#check GraphLib.no_self_loop
#check GraphLib.listV
#check GraphLib.finite_vertices
#check GraphLib.bijective_listV
#check GraphLib.bijective_listV_NoDup
#check GraphLib.bijective_vertices
#check GraphLib.listE
#check GraphLib.finite_edges
#check GraphLib.bijective_listE
#check GraphLib.bijective_listE_NoDup
#check GraphLib.bijective_edges

-- constructors
#check GraphLib.Build_Graph
#check GraphLib.Build_StepValid
#check GraphLib.Build_NoEmptyEdge
#check GraphLib.Build_UndirectedGraph
#check GraphLib.Build_StepUniqueDirected
#check GraphLib.Build_StepUniqueUndirected
#check GraphLib.Build_SimpleGraph
#check GraphLib.Build_FiniteGraph
#check GraphLib.Build_VListBijective
#check GraphLib.Build_FiniteEGraph
#check GraphLib.Build_EListBijective

open GraphLib

-- Pin source conclusions and binder order beyond name-only checks.
example {G V E : Type} [Graph G V E] [GValid G] [StepUniqueUndirected G V E]
    (g : G) (e : E) (x1 y1 x2 y2 : V) (hg : gvalid g)
    (h1 : step_aux g e x1 y1) (h2 : step_aux g e x2 y2) :
    (x1 = x2 ∧ y1 = y2) ∨ (x1 = y2 ∧ x2 = y1) :=
  step_aux_unique_undirected g e x1 y1 x2 y2 hg h1 h2

example {G V E : Type} (g : G) (pg : Graph G V E) (gv : GValid G)
    (sv : StepValid G V E) :
    ∀ x y : V, x ≠ y -> reachable g x y -> vvalid g x ∧ vvalid g y :=
  @reachable_vvalid G V E g pg gv sv

example {G V E : Type} (pg : Graph G V E) (dfn : V -> Nat) :
    ∀ (g : G) (n1 n2 : Nat) (x y : V), n1 ≥ n2 ->
      reachable_dfn_gt dfn n1 g x y -> reachable_dfn_gt dfn n2 g x y :=
  @reachable_gt_mono G V E pg dfn

example {G V E : Type} [Graph G V E] [GValid G] [FiniteGraph G V E]
    (g : G) : List V := listV g
example {G V E : Type} [Graph G V E] [GValid G] [FiniteEGraph G V E]
    (g : G) : List E := listE g

example (G : Type 1) (V : Type 2) (E : Type 3)
    (vv : G -> V -> Prop) (ev : G -> E -> Prop) (st : G -> E -> V -> V -> Prop) :
    Graph G V E := Build_Graph G V E vv ev st

run_cmd do
  let env <- Lean.getEnv
  for name in [``finite_graph_vlist_bijective, ``finite_egraph_elist_bijective,
      ``finite_graph_finite_egraph] do
    unless (env.find? name).any (fun info => match info with | .opaqueInfo _ => true | _ => false) do
      throwError "expected source-Qed opacity for {name}"
