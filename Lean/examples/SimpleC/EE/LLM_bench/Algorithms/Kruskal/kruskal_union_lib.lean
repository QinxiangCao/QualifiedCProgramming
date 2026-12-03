import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_scan_lib
namespace KruskalUnionFind
open AUXLib SumLib GraphLib GraphLib.undirected.undirected_basic
open MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
set_option maxHeartbeats 2000000
noncomputable section

theorem add_union_connectivity {g:G} {s t:St} {repr repr':Int → Int} {D:Int → Prop} {u v e:Int}
    (hvalid:gvalid s.graph_in_state) (hv:subgraph_vertex_eq s.graph_in_state g)
    (hc:union_find_connectivity_matches_state g s repr)
    (hd:∀x,x∈g.graph_vertices → D x)
    (hm:SimpleC.EE.QCP_demos_LLM.union_find_err_rel_lib.merge D repr u v repr')
    (hs:step_aux g e u v) (ha:addEdge s.graph_in_state t.graph_in_state u v e) :
    union_find_connectivity_matches_state g t repr' := by
  have hu := step_vvalid1 g e u v hs
  have hvs := step_vvalid2 g e u v hs
  have hsub : subgraph s.graph_in_state t.graph_in_state :=
    fun x y a hh => (ha.addEdge_step_aux x y a).mpr (Or.inl hh)
  have old_reachable := fun x y hh => sub_reachable s.graph_in_state t.graph_in_state (g_valid1:=hvalid) hsub x y hh
  have vertex_old : ∀x,vvalid t.graph_in_state x → vvalid g x := by
    intro x hx
    rcases (ha.addEdge_vvalid x).mp hx with hx | rfl | rfl
    · exact (hv.subgraph_vertex x).mp hx
    · exact hu
    · exact hvs
  have step_repr : ∀x y a,step_aux t.graph_in_state a x y → repr' x=repr' y := by
    intro x y a hxy
    have hx := vertex_old x (step_vvalid1 _ a x y hxy)
    have hy := vertex_old y (step_vvalid2 _ a x y hxy)
    apply (hm x y (hd x hx) (hd y hy)).mpr
    rcases (ha.addEdge_step_aux x y a).mp hxy with hh | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact Or.inl ((hc x y hx hy).mpr (step_rt s.graph_in_state x y ⟨a,hh⟩))
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  intro a b hab hbb
  constructor
  · intro he
    rcases (hm a b (hd a hab) (hd b hbb)).mp he with hold | ⟨hau,hbv⟩ | ⟨hav,hbu⟩
    · exact old_reachable a b ((hc a b hab hbb).mp hold)
    · exact reachable_trans _ _ _ (old_reachable a u ((hc a u hab hu).mp hau))
        (reachable_trans _ _ _ (step_rt t.graph_in_state u v ⟨e,addEdge2_new_step_uv _ _ _ _ _ ha⟩)
          (reachable_sym b v (old_reachable b v ((hc b v hbb hvs).mp hbv))))
    · exact reachable_trans _ _ _ (old_reachable a v ((hc a v hab hvs).mp hav))
        (reachable_trans _ _ _ (step_rt t.graph_in_state v u ⟨e,addEdge2_new_step_vu _ _ _ _ _ ha⟩)
          (reachable_sym b u (old_reachable b u ((hc b u hbb hu).mp hbu))))
  · intro hr
    change clos_refl_trans (step t.graph_in_state) a b at hr
    induction hr using clos_refl_trans_induction_1n with
    | hrefl a => rfl
    | hstep a b c hstep htail ih =>
      obtain ⟨edge,he⟩ := hstep
      exact (step_repr a b edge he).trans (ih (vertex_old b (step_vvalid2 _ edge a b he)) hbb)

theorem selected_edge_fresh {g:G} {s:St} {e:Int}
    (hv:subgraph_vertex_eq s.graph_in_state g) (hg:gvalid s.graph_in_state)
    (he:state_selectable_edge g s e) : ¬evalid s.graph_in_state e := by
  intro hmem
  obtain ⟨u,v,hs⟩ := no_empty_edge s.graph_in_state e hg hmem
  exact he.2 u v (hv.subgraph_step_aux u v e hs) (step_rt s.graph_in_state u v ⟨e,hs⟩)

theorem uf_add_connectivity {n m:Int} {ou ov ow:List Int} {g:G} {s t:St} {repr repr':Int → Int} {u v e:Int}
    (hm:array_graph n m ou ov ow g) (hg:gvalid s.graph_in_state)
    (hv:subgraph_vertex_eq s.graph_in_state g) (hc:union_find_connectivity_matches_state g s repr)
    (hmerge:uf_merge n repr u v repr') (hs:step_aux g e u v)
    (ha:addEdge s.graph_in_state t.graph_in_state u v e) :
    union_find_connectivity_matches_state g t repr' :=
  add_union_connectivity hg hv hc (fun x hx => array_graph_vertex_range hm hx) hmerge.2.2 hs ha
def next_state (s:St) (u v e:Int) : St := ⟨add_edge_graph s.graph_in_state u v e⟩

theorem selected_transition {g:G} {order:List Int} {i chosen u v e:Int} {s:St}
    (henv:KruskalEnv g) (hscan:kruskal_scan_state g order i chosen s)
    (hselected:selected_edge_is_min_edge g order i s e) (hpair:selected_edge_pair g e u v)
    (hi:i<KruskalUnionFind.graph_edge_count g) (hc:chosen<KruskalUnionFind.graph_vertex_count g-1) :
    selected_edge_add_to_mst s (next_state s u v e) u v e ∧
    kruskal_scan_state g order (i+1) (chosen+1) (next_state s u v e) := by
  have hg := hscan.2.2.2.2.1
  have hf := selected_edge_fresh hg.2.2.2 hg.2.2.1 hselected.2.1
  have hadd := add_edge_graph_addEdge s.graph_in_state u v e hg.2.2.1 hf
  have hgreedy := greedy_add g s (next_state s u v e) u v e henv.1 hg hpair hadd hselected.2.2
  have hcount : chosen+1=KruskalUnionFind.graph_edge_count (next_state s u v e).graph_in_state := by
    change chosen+1=Zlength (e::s.graph_in_state.graph_edges).dedup
    rw [List.dedup_cons_of_notMem hf]
    have hh := hscan.2.2.1
    change chosen=Zlength s.graph_in_state.graph_edges.dedup at hh
    simp only [Zlength,List.length_cons,Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one] at *
    omega
  have hphase := scan_phase_from_greedy henv hgreedy hcount (by have hh:=hscan.2.1.1.1; omega)
  refine ⟨hadd,⟨⟨by have hh:=hscan.1; omega,by omega⟩,hphase,hcount,?_,hgreedy,?_⟩⟩
  · constructor
    · intro a ha
      rcases (hadd.addEdge_evalid a).mp ha with ha | rfl
      · exact hscan.2.2.2.1.1 a ha
      · exact hselected.2.1.1
    · intro a x y hxy; exact hgreedy.2.2.2.subgraph_step_aux x y a hxy
  · intro k hk hsel
    by_cases hki:k<i
    · apply hscan.2.2.2.2.2 k ⟨hk.1,hki⟩
      refine ⟨hsel.1,?_⟩
      intro x y hxy hr
      apply hsel.2 x y hxy
      exact sub_reachable _ _ (g_valid1:=hg.2.2.1)
        (fun x y a ha => (hadd.addEdge_step_aux x y a).mpr (Or.inl ha)) x y hr
    · have hke:k=i := by omega
      subst k
      rw [←hselected.1] at hsel
      exact hsel.2 u v hpair (step_rt _ u v ⟨e,addEdge2_new_step_uv _ _ _ _ _ hadd⟩)

theorem safe_selected_step {g:G} {s t:St} {u v e:Int} {X:Unit → St → Prop}
    (hsel:MaxMinLib.min_object_of_subset MaxMinLib.Z_op_le (state_selectable_edge g s) (weight g) e)
    (hpair:selected_edge_pair g e u v) (ha:selected_edge_add_to_mst s t u v e)
    (hs:safeExec (kruskal_state_is s) (KruskalProg g) X) :
    safeExec (kruskal_state_is t) (KruskalProg g) X := by
  obtain ⟨s0,hs0,hsafe⟩ := hs
  change s0=s at hs0
  subst s0
  refine ⟨t,rfl,?_⟩
  intro r z hz
  apply hsafe r z
  apply (while_unfold _ _ s r z).mpr
  left
  refine ⟨(),s,⟨⟨e,hsel.1⟩,rfl⟩,(),t,?_,hz⟩
  exact ⟨e,s,⟨hsel,rfl⟩,(u,v),s,⟨hpair,rfl⟩,ha⟩
end
end KruskalUnionFind
