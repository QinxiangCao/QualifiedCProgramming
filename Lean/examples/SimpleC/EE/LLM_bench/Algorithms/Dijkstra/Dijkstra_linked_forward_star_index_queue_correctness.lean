import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_refines
namespace DijkstraIndexQueue
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
noncomputable section
set_option maxHeartbeats 600000

def LoopInv (g:G) (src:Int) (q:Queue) (s:state):Prop:=
  ∃vs values,graph_state_model g vs values s ∧ dijkstra_heap_loop_state g src vs values q ∧
    heap_queue_loop_capacity_state g vs q ∧ heap_queue_refines_unvisited_dist g vs values q ∧ dijkstra_heap_loop_phase_state g src vs values q

def EdgeInv (g:G) (src u d:Int) (hv tv wv nv:List Int) (acc:Int×Queue) (s:state):Prop:=
  ∃vs values,graph_state_model g vs values s ∧ dijkstra_heap_edge_loop_state g src vs u d acc.1 values acc.2 ∧
    heap_queue_edge_capacity_state g vs u acc.1 hv tv nv acc.2 ∧ heap_queue_refines_unvisited_dist g vs values acc.2 ∧ dijkstra_heap_edge_phase_state g src u d acc.1 hv tv wv nv vs values acc.2

abbrev DijkstraPost:=DijkstraDecreaseKey.DijkstraPost

theorem heap_edge_body_preserves {g:G} {m src u d:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (acc:Int×Queue):
    Hoare (EdgeInv g src u d hv tv wv nv acc) (dijkstra_heap_lfs_edge_body hv tv wv nv u d acc)
      (fun r s=>match r with | .by_continue a=>EdgeInv g src u d hv tv wv nv a s | .by_break q=>LoopInv g src q s):=by
  rcases acc with ⟨e,q⟩
  intro s r t hi hc
  obtain ⟨vs,values,hmodel,hs,hcap,hex,hphase⟩:=hi
  rcases hc with hc|hc
  · obtain ⟨a,s1,⟨he,hs1⟩,hr,ht⟩:=hc
    change e= -1 at he
    subst e;subst s1;subst r;subst t
    exact ⟨vs,values,hmodel,hs.1,heap_queue_edge_capacity_finish hcap,hex,heap_phase_finish hm hs hphase⟩
  · obtain ⟨a,s1,⟨hne,hs1⟩,hc⟩:=hc
    subst s1
    have he:edge_index m e:=by
      have hb:=next_chain_target_bounds (heap_phase_chain hphase hne)
      have hn:=hm.2.2.2.2.1.2.2.1
      change Zlength nv=m at hn
      rw [hn] at hb;exact hb
    have hf:=current_edge_facts hm hs.2.1 (heap_phase_chain hphase hne) he
    have hb:=heap_phase_candidate_bounds hm he hne hs hphase
    rcases hc with hc|hc
    · obtain ⟨a,s2,⟨hcond,hs2⟩,b,s3,hset,q',s4,⟨hpush,hs4⟩,hr,ht⟩:=hc
      subst s2;subst s3;subst s4;subst r;subst t
      have hbetter:d+Znth e wv 0<dist_cell values (Znth e tv 0):=by
        have hh:=hcond.2.2
        rw [graph_state_model_state_distance_cell hmodel hf.target_valid] at hh;exact hh
      have hnv:=heap_phase_relax_unvisited hm he hne hs hphase hbetter
      have hswrite:=heap_edge_state_write hm he hne hs hphase
      have hsnext:=heap_edge_state_next hm he hswrite
      have hcap':=heap_queue_edge_capacity_push hm hs.2.1 he hpush hcap
      subst q'
      refine ⟨vs,replace_Znth (Znth e tv 0) (d+Znth e wv 0) values,?_,?_,hcap',?_,?_⟩
      · exact graph_state_model_replace_Znth_set_state_distance hmodel hf.target_valid hf.target_storage ⟨hb.1,by omega⟩
      · exact ⟨⟨hsnext.1.1,hsnext.1.2.1,hsnext.1.2.2.1,hsnext.1.2.2.2.1,hsnext.1.2.2.2.2.1,
          heap_queue_push_items_valid hs.1.2.2.2.2.2 hf.target_valid ⟨hb.1,by omega⟩⟩,hsnext.2⟩
      · exact heap_queue_push_refines ⟨rfl,hm.1.1⟩ hs.1.2.2.2.1 hf.target_valid hnv hs.1.2.2.2.2.2 hex hbetter hb
      · exact heap_phase_relax_update hm he hne hs hphase hbetter
    · obtain ⟨a,s2,⟨hcond,hs2⟩,hr,ht⟩:=hc
      subst s2;subst r;subst t
      have hw:0≤Znth e wv 0:=(forward_star_model_edge_bounds hm he).2.2.1
      have hskip:dist_cell values (Znth e tv 0)≤d+Znth e wv 0:=by
        rcases hcond with hh|hh|hh
        · change Znth e wv 0<0 at hh;omega
        · change d>infinity-Znth e wv 0 at hh;omega
        · rw [graph_state_model_state_distance_cell hmodel hf.target_valid] at hh;exact hh
      exact ⟨vs,values,hmodel,heap_edge_state_next hm he hs,heap_queue_edge_capacity_skip hm hs.2.1 he hcap,hex,
        heap_phase_skip_update hm he hne hs hphase hskip⟩

theorem heap_edge_loop_preserves {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {q:Queue}
    (hm:forward_star_model g m hv tv wv nv):
    Hoare (EdgeInv g src u d hv tv wv nv (e,q)) (dijkstra_heap_lfs_edge_loop hv tv wv nv u d e q) (LoopInv g src):=by
  apply Hoare_repeat_break
  intro acc s r t hi hc
  have hh:=heap_edge_body_preserves (src:=src) (u:=u) (d:=d) hm acc s r t hi hc
  cases r <;> exact hh

theorem heap_loop_empty_post {g:G} {src:Int} {q:Queue} {s:state}
    (hi:LoopInv g src q s) (he:mlist q=[]):DijkstraPost g src () s:=by
  obtain ⟨vs,values,hmodel,hs,hcap,hex,hphase⟩:=hi
  obtain ⟨out,hout,hcorrect⟩:=heap_loop_empty_shortest hs hex hphase he
  intro values' hvalues'
  refine ⟨out,⟨hvalues'.1,hvalues'.2.1,?_⟩,hcorrect⟩
  intro v hv
  rw [hvalues'.2.2 v hv,←hmodel.1.2.2 v hv,hout.2.2 v hv]

theorem heap_loop_body_preserves {g:G} {m src:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (q:Queue):
    Hoare (LoopInv g src q) (dijkstra_heap_lfs_loop_body hv tv wv nv q)
      (fun r s=>match r with | .by_continue q'=>LoopInv g src q' s | .by_break a=>DijkstraPost g src a s):=by
  intro s r t hi hc
  rcases hc with hc|hc
  · obtain ⟨a,s1,⟨he,hs1⟩,hr,ht⟩:=hc
    subst s1;subst r;subst t;exact heap_loop_empty_post hi he
  · obtain ⟨a,s1,⟨hne,hs1⟩,⟨⟨q',u⟩,d⟩,s2,⟨hpop,hs2⟩,hc⟩:=hc
    subst s1;subst s2
    obtain ⟨vs,values,hmodel,hs,hcap,hex,hphase⟩:=hi
    have hu:vertex_valid g u:=(hs.2.2.2.2.2 (d,u) (queue_pop_properties hpop).1).1
    have hafter:dijkstra_heap_after_pop_refines g src hv tv wv nv vs values q' u d (fun _ _=>True):=
      ⟨⟨s,hmodel,fun _ _ _=>True.intro⟩,heap_queue_capacity_pop hcap hpop,q,hs,hex,hpop,hphase⟩
    rcases hc with hc|hc
    · obtain ⟨a,s3,⟨htest,hs3⟩,b,s4,hvisit,qdone,s5,hedge,hr,ht⟩:=hc
      subst s3;subst s4;subst r;subst t
      have hd:d=dist_cell values u:=by rw [graph_state_model_state_distance_cell hmodel hu] at htest;exact htest
      let after:Int→Prop:=fun v=>vs v ∨ v=u
      have ha:visited_set_add vs u after:=fun _=>Iff.rfl
      have hh:=heap_after_pop_fresh hm hu hd ha hafter
      have heinv:EdgeInv g src u d hv tv wv nv (Znth u hv 0,q') (set_state_visited u s):=
        ⟨after,values,graph_state_model_visit_state hmodel hu ha,hh.1,hh.2.2⟩
      exact heap_edge_loop_preserves hm _ _ _ heinv hedge
    · obtain ⟨a,s3,⟨htest,hs3⟩,hr,ht⟩:=hc
      subst s3;subst r;subst t
      have hd:d≠dist_cell values u:=by rw [graph_state_model_state_distance_cell hmodel hu] at htest;exact htest
      have hh:=heap_after_pop_stale hu hd hafter
      exact ⟨vs,values,hmodel,hh.1,hh.2.2⟩

theorem dijkstra_heap_program_correct {g:G} {m src:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (hsrc:vertex_valid g src) (hn:nonnegative_edges g)
    (hb:shortest_path_relaxation_bounded g src infinity):
    Hoare (fun s=>s=initial_state src) (dijkstra_heap_lfs_program src hv tv wv nv) (DijkstraPost g src):=by
  intro s a t hs hc
  subst s
  have hg:graph_has_size g g.vertex_count:=⟨rfl,hm.1.1⟩
  have hn0:0<g.vertex_count:=by have hv:=hsrc;change 0≤src ∧ src<g.vertex_count at hv;omega
  have hi:=initial_dist_values_init ⟨hn0,hm.1.1.2⟩ hsrc
  have he:visited_set_empty (fun _=>False):=fun _=>id
  have hinit:LoopInv g src (singleton_source_queue src) (initial_state src):=
    ⟨(fun _=>False),initial_dist_values src,dijkstra_init_dist_graph_state_model_initial hg hsrc he hi,
      heap_initial_loop_state hg hm.1 hsrc hn he hi,heap_queue_capacity_singleton,
      heap_queue_singleton_refines hg hsrc he hi,Or.inl ⟨he,hi,hb,rfl⟩⟩
  apply Hoare_repeat_break (dijkstra_heap_lfs_loop_body hv tv wv nv) (LoopInv g src) (DijkstraPost g src) ?_ _ _ _ _ hinit hc
  intro q s r t hi hc
  have hh:=heap_loop_body_preserves (src:=src) hm q s r t hi hc
  cases r <;> exact hh
end
end DijkstraIndexQueue
