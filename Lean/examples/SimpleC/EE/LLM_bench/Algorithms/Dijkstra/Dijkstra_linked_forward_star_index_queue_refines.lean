import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_bridge
namespace DijkstraIndexQueue
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
noncomputable section
set_option maxHeartbeats 600000

theorem heap_initial_to_loop_refines {g:G} {n src:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {X:Unit→state→Prop}
    (hg:graph_has_size g n) (hs:vertex_valid g src) (he:visited_set_empty vs) (hi:dijkstra_init_dist n src values)
    (hr:dijkstra_heap_lfs_initial_refines g src hv tv wv nv X):
    dijkstra_heap_loop_refines g src hv tv wv nv vs values (singleton_source_queue src) X:=by
  refine ⟨?_,heap_queue_capacity_singleton,heap_queue_singleton_refines hg hs he hi,Or.inl ⟨he,?_,hr.2,rfl⟩⟩
  · obtain ⟨s,rfl,h⟩:=hr.1
    exact ⟨initial_state src,dijkstra_init_dist_graph_state_model_initial hg hs he hi,h⟩
  · rw [hg.1];exact hi

theorem heap_loop_refines_pop {g:G} {src u d:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q q':Queue} {X:Unit→state→Prop}
    (hs:dijkstra_heap_loop_state g src vs values q) (hp:index_queue_pop_result q q' u d)
    (hr:dijkstra_heap_loop_refines g src hv tv wv nv vs values q X):
    dijkstra_heap_after_pop_refines g src hv tv wv nv vs values q' u d X:=by
  have hne:mlist q≠[]:=by intro hh;have hx:=(queue_pop_properties hp).1;rw [hh] at hx;cases hx
  refine ⟨?_,heap_queue_capacity_pop hr.2.1 hp,q,hs,hr.2.2.1,hp,hr.2.2.2⟩
  obtain ⟨s,hmodel,hsafe⟩:=hr.1
  refine ⟨s,hmodel,?_⟩
  intro a t hc
  apply hsafe a t
  apply (repeat_break_unfold (dijkstra_heap_lfs_loop_body hv tv wv nv) q s a t).mpr
  rcases hc with hc|hc
  · obtain ⟨unit,s1,htest,unit2,s2,hvisit,Mdone,s3,hinner,houter⟩:=hc
    refine ⟨.by_continue Mdone,s3,?_,houter⟩
    exact Or.inr ⟨(),s,⟨hne,rfl⟩,((q',u),d),s,⟨hp,rfl⟩,Or.inl ⟨unit,s1,htest,unit2,s2,hvisit,Mdone,s3,hinner,rfl,rfl⟩⟩
  · obtain ⟨unit,s1,htest,houter⟩:=hc
    refine ⟨.by_continue q',s1,?_,houter⟩
    exact Or.inr ⟨(),s,⟨hne,rfl⟩,((q',u),d),s,⟨hp,rfl⟩,Or.inr ⟨unit,s1,htest,rfl,rfl⟩⟩

theorem heap_after_pop_stale {g:G} {src u d:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue} {X:Unit→state→Prop}
    (hu:vertex_valid g u) (hd:d≠dist_cell values u)
    (hr:dijkstra_heap_after_pop_refines g src hv tv wv nv vs values q u d X):
    dijkstra_heap_loop_state g src vs values q ∧ dijkstra_heap_loop_refines g src hv tv wv nv vs values q X:=by
  obtain ⟨hsafe,hcap,before,hs,hex,hpop,hphase⟩:=hr
  refine ⟨⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,heap_queue_pop_items_valid hs.2.2.2.2.2 hpop⟩,
    ?_,hcap,heap_queue_pop_stale hex hpop hd,heap_stale_phase hs hpop hd hphase⟩
  obtain ⟨s,hmodel,hsafe⟩:=hsafe
  refine ⟨s,hmodel,?_⟩
  intro a t hc
  apply hsafe a t
  apply Or.inr
  refine ⟨(),s,⟨?_,rfl⟩,hc⟩
  change d ≠ state_distance_cell u s
  rw [graph_state_model_state_distance_cell hmodel hu];exact hd

theorem heap_after_pop_fresh {g:G} {m src u d:Int} {hv tv wv nv:List Int} {before after:Int→Prop} {values:List Int} {q:Queue} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u) (hd:d=dist_cell values u)
    (ha:visited_set_add before u after)
    (hr:dijkstra_heap_after_pop_refines g src hv tv wv nv before values q u d X):
    dijkstra_heap_edge_loop_state g src after u d (Znth u hv 0) values q ∧
    dijkstra_heap_edge_loop_refines g src u d (Znth u hv 0) hv tv wv nv after values q X:=by
  obtain ⟨hsafe,hcap,q0,hs,hex,hpop,hphase⟩:=hr
  have hmem:=(queue_pop_properties hpop).1
  have hnu:=hex.2.1 d u hmem hd
  refine ⟨⟨⟨hs.1,hs.2.1,hs.2.2.1,hs.2.2.2.1,hs.2.2.2.2.1,
    heap_queue_pop_items_valid hs.2.2.2.2.2 hpop⟩,hu,hd.symm,forward_star_head_0_lower_bound hm hu⟩,?_,
    heap_queue_edge_capacity_start ha hnu (forward_star_head_0_nil_or_chain hm hu) hcap,
    heap_queue_pop_visit hex hpop hd ha,heap_after_pop_phase hm hs hex hpop hd ha hphase⟩
  obtain ⟨s,hmodel,hsafe⟩:=hsafe
  refine ⟨set_state_visited u s,graph_state_model_visit_state hmodel hu ha,?_⟩
  intro a t hc
  apply hsafe a t
  apply Or.inl
  refine ⟨(),s,⟨?_,rfl⟩,(),set_state_visited u s,rfl,hc⟩
  change d = state_distance_cell u s
  rw [graph_state_model_state_distance_cell hmodel hu];exact hd

theorem heap_loop_refines_empty {g:G} {src:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue} {X:Unit→state→Prop}
    (he:mlist q=[]) (hr:dijkstra_heap_loop_refines g src hv tv wv nv vs values q X):
    safeExec (graph_state_model g vs values) (ret ()) X:=by
  obtain ⟨s,hmodel,hsafe⟩:=hr.1
  refine ⟨s,hmodel,?_⟩
  rintro a t ⟨rfl,rfl⟩
  apply hsafe () s
  apply (repeat_break_unfold (dijkstra_heap_lfs_loop_body hv tv wv nv) q s () s).mpr
  exact ⟨.by_break (),s,Or.inl ⟨(),s,⟨he,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

theorem heap_edge_break {g:G} {m src u d:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (hs:dijkstra_heap_edge_loop_state g src vs u d (-1) values q)
    (hr:dijkstra_heap_edge_loop_refines g src u d (-1) hv tv wv nv vs values q X):
    dijkstra_heap_loop_refines g src hv tv wv nv vs values q X:=by
  refine ⟨?_,heap_queue_edge_capacity_finish hr.2.1,hr.2.2.1,heap_phase_finish hm hs hr.2.2.2⟩
  obtain ⟨s,hmodel,hsafe⟩:=hr.1
  refine ⟨s,hmodel,?_⟩
  intro a t hc
  apply hsafe a t
  refine ⟨q,s,?_,hc⟩
  apply (repeat_break_unfold (dijkstra_heap_lfs_edge_body hv tv wv nv u d) (-1,q) s q s).mpr
  exact ⟨.by_break q,s,Or.inl ⟨(),s,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩

theorem heap_edge_skip {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hr:dijkstra_heap_edge_loop_refines g src u d e hv tv wv nv vs values q X)
    (hskip:dist_cell values (Znth e tv 0)≤d+Znth e wv 0):
    dijkstra_heap_edge_loop_refines g src u d (Znth e nv 0) hv tv wv nv vs values q X:=by
  have hf:=current_edge_facts hm hs.2.1 (heap_phase_chain hr.2.2.2 hne) he
  refine ⟨?_,heap_queue_edge_capacity_skip hm hs.2.1 he hr.2.1,hr.2.2.1,heap_phase_skip_update hm he hne hs hr.2.2.2 hskip⟩
  obtain ⟨s,hmodel,hsafe⟩:=hr.1
  refine ⟨s,hmodel,?_⟩
  intro a t hc
  obtain ⟨Mdone,mid,hinner,houter⟩:=hc
  apply hsafe a t
  refine ⟨Mdone,mid,?_,houter⟩
  apply (repeat_break_unfold (dijkstra_heap_lfs_edge_body hv tv wv nv u d) (e,q) s Mdone mid).mpr
  refine ⟨.by_continue (Znth e nv 0,q),s,?_,hinner⟩
  apply Or.inr
  refine ⟨(),s,⟨hne,rfl⟩,Or.inr ⟨(),s,⟨Or.inr (Or.inr ?_),rfl⟩,rfl,rfl⟩⟩
  rw [graph_state_model_state_distance_cell hmodel hf.target_valid];exact hskip

theorem heap_edge_relax {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hr:dijkstra_heap_edge_loop_refines g src u d e hv tv wv nv vs values q X)
    (hc:d+Znth e wv 0<dist_cell values (Znth e tv 0)):
    dijkstra_heap_after_relax_refines g src u d e (Znth e tv 0) (d+Znth e wv 0) hv tv wv nv vs
      (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) q X:=by
  have hf:=current_edge_facts hm hs.2.1 (heap_phase_chain hr.2.2.2 hne) he
  have hb:=heap_phase_candidate_bounds hm he hne hs hr.2.2.2
  have hnv:=heap_phase_relax_unvisited hm he hne hs hr.2.2.2 hc
  have hw:=(forward_star_model_edge_bounds hm he).2.2.1
  refine ⟨?_,hr.2.1,?_⟩
  · obtain ⟨s,hmodel,hsafe⟩:=hr.1
    refine ⟨set_state_distance (Znth e tv 0) (d+Znth e wv 0) s,
      graph_state_model_replace_Znth_set_state_distance hmodel hf.target_valid hf.target_storage ⟨hb.1,by omega⟩,?_⟩
    intro a t hcont
    obtain ⟨q',s1,⟨hpush,hs1⟩,Mdone,mid,hinner,houter⟩:=hcont
    subst s1
    apply hsafe a t
    refine ⟨Mdone,mid,?_,houter⟩
    apply (repeat_break_unfold (dijkstra_heap_lfs_edge_body hv tv wv nv u d) (e,q) s Mdone mid).mpr
    refine ⟨.by_continue (Znth e nv 0,q'),set_state_distance (Znth e tv 0) (d+Znth e wv 0) s,?_,hinner⟩
    apply Or.inr
    refine ⟨(),s,⟨hne,rfl⟩,Or.inl ?_⟩
    refine ⟨(),s,⟨⟨hw,by change d≤infinity-Znth e wv 0;omega,?_⟩,rfl⟩,
      (),set_state_distance (Znth e tv 0) (d+Znth e wv 0) s,rfl,
      q',set_state_distance (Znth e tv 0) (d+Znth e wv 0) s,⟨hpush,rfl⟩,rfl,rfl⟩
    rw [graph_state_model_state_distance_cell hmodel hf.target_valid];exact hc
  · intro q' hpush
    subst q'
    exact ⟨heap_queue_push_refines ⟨rfl,hm.1.1⟩ hs.1.2.2.2.1 hf.target_valid hnv hs.1.2.2.2.2.2 hr.2.2.1 hc hb,
      heap_phase_relax_update hm he hne hs hr.2.2.2 hc⟩

theorem heap_after_relax_push {g:G} {m src u d e c:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q q':Queue} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hu:vertex_valid g u)
    (hr:dijkstra_heap_after_relax_refines g src u d e (Znth e tv 0) c hv tv wv nv vs values q X)
    (hp:index_queue_push_result q q' (Znth e tv 0) c):
    dijkstra_heap_edge_loop_refines g src u d (Znth e nv 0) hv tv wv nv vs values q' X:=by
  refine ⟨?_,heap_queue_edge_capacity_push hm hu he hp hr.2.1,(hr.2.2 q' hp).1,(hr.2.2 q' hp).2⟩
  obtain ⟨s,hmodel,hsafe⟩:=hr.1
  exact ⟨s,hmodel,fun a t hc=>hsafe a t ⟨q',s,⟨hp,rfl⟩,hc⟩⟩
end
end DijkstraIndexQueue
