import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_capacity
namespace DijkstraIndexQueue
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
noncomputable section
set_option maxHeartbeats 600000

theorem loop_state_as_dk {g:G} {src:Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (h:dijkstra_heap_loop_state g src vs values q):
    DijkstraDecreaseKey.dijkstra_dk_map_loop_state g src vs values DijkstraDecreaseKey.partial_map_empty:=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,fun _ _ hh=>by cases hh⟩
theorem edge_state_as_dk {g:G} {src u d e:Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (h:dijkstra_heap_edge_loop_state g src vs u d e values q):
    DijkstraDecreaseKey.dijkstra_dk_map_edge_loop_state g src vs u d e values DijkstraDecreaseKey.partial_map_empty:=⟨loop_state_as_dk h.1,h.2⟩

theorem heap_phase_chain {g:G} {src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (h:dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q) (hne:e≠ -1):next_chain nv (Znth u hv (-1)) e:=
  DijkstraDecreaseKey.dijkstra_dk_phase_chain (M:=DijkstraDecreaseKey.partial_map_empty) h hne

theorem heap_phase_candidate_bounds {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hp:dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q):0≤d+Znth e wv 0 ∧ d+Znth e wv 0<infinity:=
  DijkstraDecreaseKey.dijkstra_dk_map_edge_phase_candidate_bounds hm he hne (edge_state_as_dk hs) hp

theorem heap_phase_relax_unvisited {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hp:dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q)
    (hc:d+Znth e wv 0<dist_cell values (Znth e tv 0)):¬vs (Znth e tv 0):=
  DijkstraDecreaseKey.dijkstra_dk_map_edge_phase_relax_neighbor_unvisited hm he hne (edge_state_as_dk hs) hp hc

theorem heap_phase_relax_update {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q q':Queue}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hp:dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q)
    (hc:d+Znth e wv 0<dist_cell values (Znth e tv 0)):
    dijkstra_heap_edge_phase_state g src u d (Znth e nv 0) hv tv wv nv vs (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) q':=
  DijkstraDecreaseKey.dijkstra_dk_map_edge_phase_relax_update hm he hne (edge_state_as_dk hs) hp hc

theorem heap_phase_skip_update {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hp:dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q)
    (hc:dist_cell values (Znth e tv 0)≤d+Znth e wv 0):
    dijkstra_heap_edge_phase_state g src u d (Znth e nv 0) hv tv wv nv vs values q:=
  DijkstraDecreaseKey.dijkstra_dk_map_edge_phase_skip_update hm he hne (edge_state_as_dk hs) hp hc

theorem heap_phase_finish {g:G} {m src u d:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv) (hs:dijkstra_heap_edge_loop_state g src vs u d (-1) values q)
    (hp:dijkstra_heap_edge_phase_state g src u d (-1) hv tv wv nv vs values q):dijkstra_heap_loop_phase_state g src vs values q:=by
  have hh:=DijkstraDecreaseKey.dijkstra_dk_map_edge_phase_finish_to_loop_phase hm (edge_state_as_dk hs) hp
  rcases hh with hboot|hnormal
  · have heq:=hboot.2.2.2
    have hh:=congrFun heq src
    simp only [DijkstraDecreaseKey.partial_map_empty,DijkstraDecreaseKey.singleton_source_map,
      SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib.partial_map_add,
      ite_true,reduceCtorEq] at hh
  · exact Or.inr hnormal

theorem heap_edge_state_next {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q):dijkstra_heap_edge_loop_state g src vs u d (Znth e nv 0) values q:=by
  have hh:=DijkstraDecreaseKey.dijkstra_dk_map_edge_loop_state_next hm he (edge_state_as_dk hs)
  exact ⟨hs.1,hh.2⟩

theorem heap_edge_state_write {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_heap_edge_loop_state g src vs u d e values q)
    (hp:dijkstra_heap_edge_phase_state g src u d e hv tv wv nv vs values q):
    dijkstra_heap_edge_loop_state g src vs u d e (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) q:=by
  have hh:=DijkstraDecreaseKey.dijkstra_dk_edge_loop_state_write hm he hne (edge_state_as_dk hs) hp
  exact ⟨⟨hh.1.1,hh.1.2.1,hh.1.2.2.1,hh.1.2.2.2.1,hh.1.2.2.2.2.1,hs.1.2.2.2.2.2⟩,hh.2⟩

theorem heap_queue_singleton_refines {g:G} {n src:Int} {vs:Int→Prop} {values:List Int}
    (hg:graph_has_size g n) (hsrc:vertex_valid g src) (he:visited_set_empty vs) (hi:dijkstra_init_dist n src values):
    heap_queue_refines_unvisited_dist g vs values (singleton_source_queue src):=by
  have hs:dist_cell values src=0:=by
    have hb:=(graph_has_size_vertex_valid_bounds hg hsrc).2
    simpa only [ite_true] using hi.2.2.2.2 src hb
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro v hv hn hf
    have hb:=(graph_has_size_vertex_valid_bounds hg hv).2
    by_cases hh:v=src
    · subst v;rw [hs];exact List.mem_cons_self
    · rw [hi.2.2.2.2 v hb,if_neg hh] at hf;omega
  · intro d v hm _
    have hh:(d,v)=(0,src):=List.mem_singleton.mp hm
    cases hh;exact he src
  · intro d v hm
    have hh:(d,v)=(0,src):=List.mem_singleton.mp hm
    cases hh;rw [hs]
  · intro d v hm
    have hh:(d,v)=(0,src):=List.mem_singleton.mp hm
    cases hh;decide
  · exact List.nodup_singleton _

theorem heap_initial_loop_state {g:G} {n src:Int} {vs:Int→Prop} {values:List Int}
    (hg:graph_has_size g n) (hw:graph_wf g) (hsrc:vertex_valid g src) (hn:nonnegative_edges g)
    (he:visited_set_empty vs) (hi:dijkstra_init_dist n src values):dijkstra_heap_loop_state g src vs values (singleton_source_queue src):=by
  refine ⟨hw,hsrc,hn,hi.1,hi.2.1,?_⟩
  intro item hm
  have hh:item=heap_item 0 src:=List.mem_singleton.mp hm
  subst item
  change vertex_valid g src ∧ 0≤(0:Int) ∧ 0≤infinity
  exact ⟨hsrc,by decide,by decide⟩

theorem singleton_queue_pop {src u d:Int} {q:Queue} (hp:index_queue_pop_result (singleton_source_queue src) q u d):u=src ∧ d=0:=by
  have hh:(d,u)=(0,src):=List.mem_singleton.mp (queue_pop_properties hp).1
  cases hh;exact ⟨rfl,rfl⟩

theorem heap_after_pop_phase {g:G} {m src u d:Int} {hv tv wv nv:List Int} {before after:Int→Prop} {values:List Int} {q q':Queue}
    (hm:forward_star_model g m hv tv wv nv) (hs:dijkstra_heap_loop_state g src before values q)
    (hex:heap_queue_refines_unvisited_dist g before values q) (hp:index_queue_pop_result q q' u d)
    (hd:d=dist_cell values u) (ha:visited_set_add before u after)
    (hphase:dijkstra_heap_loop_phase_state g src before values q):
    dijkstra_heap_edge_phase_state g src u d (Znth u hv 0) hv tv wv nv after values q':=by
  have hmem:=(queue_pop_properties hp).1
  have hi:=hs.2.2.2.2.2 (d,u) hmem
  have hdf:=hex.2.2.2.1 d u hmem
  have hchain:=forward_star_head_0_nil_or_chain hm hi.1
  refine ⟨⟨hi.2.1,hdf⟩,?_⟩
  rcases hphase with ⟨he,hinit,hb,hq⟩|⟨hvalid,hb,hmath⟩
  · rw [hq] at hp
    obtain ⟨hu,hd0⟩:=singleton_queue_pop hp
    subst u;subst d
    refine Or.inl ⟨?_,hb,rfl,rfl,hchain,?_⟩
    · intro v;rw [ha v];exact ⟨fun h=>h.elim (fun h=>(he v h).elim) id,Or.inr⟩
    · exact dijkstra_init_dist_first_step_math_state_empty hi.1 hinit (fun e=>forward_star_done_edge_set_head_empty hm hi.1)
  · refine Or.inr ⟨before,values,hvalid,hb,ha,hd,hchain,?_⟩
    exact dijkstra_edge_math_state_empty hi.1 ha hmath
      (heap_queue_pop_selected_min ⟨rfl,hm.1.1⟩ hs.2.2.2.2.1 hs.2.2.2.2.2 hex hp hd)
      (fun e=>forward_star_done_edge_set_head_empty hm hi.1)

theorem heap_stale_phase {g:G} {src u d:Int} {before:Int→Prop} {values:List Int} {q q':Queue}
    (hs:dijkstra_heap_loop_state g src before values q) (hp:index_queue_pop_result q q' u d)
    (hd:d≠dist_cell values u) (hphase:dijkstra_heap_loop_phase_state g src before values q):dijkstra_heap_loop_phase_state g src before values q':=by
  rcases hphase with ⟨he,hi,hb,hq⟩|hn
  · rw [hq] at hp
    obtain ⟨hu,hd0⟩:=singleton_queue_pop hp
    subst u;subst d
    have hh:=hi.2.2.2.2 src hs.2.1
    apply False.elim;apply hd
    simpa only [ite_true] using hh.symm
  · exact Or.inr hn

theorem heap_loop_empty_shortest {g:G} {src:Int} {vs:Int→Prop} {values:List Int} {q:Queue}
    (hs:dijkstra_heap_loop_state g src vs values q) (hex:heap_queue_refines_unvisited_dist g vs values q)
    (hp:dijkstra_heap_loop_phase_state g src vs values q) (he:mlist q=[]):dijkstra_shortest_dist g src values:=by
  rcases hp with ⟨_,_,_,rfl⟩|hn
  · cases he
  · have hmap:DijkstraDecreaseKey.map_queue_exact_unvisited_dist g vs values DijkstraDecreaseKey.partial_map_empty:=by
      constructor
      · intro v k h;cases h
      · intro v hv hn hf
        have hh:=hex.1 v hv hn hf;rw [he] at hh;cases hh
    exact DijkstraDecreaseKey.dijkstra_dk_loop_empty_shortest (loop_state_as_dk hs) hmap (Or.inr hn) (fun _ _ h=>by cases h)
end
end DijkstraIndexQueue
