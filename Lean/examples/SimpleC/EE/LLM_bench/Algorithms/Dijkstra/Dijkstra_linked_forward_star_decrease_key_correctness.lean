import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_manual_lib
namespace DijkstraDecreaseKey
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
noncomputable section
set_option maxHeartbeats 600000

def LoopInv (g:G) (src:Int) (M:partial_map) (s:state):Prop:=
  ∃vs values,graph_state_model g vs values s ∧ dijkstra_dk_map_loop_state g src vs values M ∧
    map_queue_exact_unvisited_dist g vs values M ∧ dijkstra_dk_map_loop_phase_state g src vs values M

def EdgeInv (g:G) (src u d:Int) (hv tv wv nv:List Int) (acc:Int×partial_map) (s:state):Prop:=
  ∃vs values,graph_state_model g vs values s ∧ dijkstra_dk_map_edge_loop_state g src vs u d acc.1 values acc.2 ∧
    map_queue_exact_unvisited_dist g vs values acc.2 ∧ dijkstra_dk_map_edge_phase_state g src u d acc.1 hv tv wv nv vs values acc.2

def DijkstraPost (g:G) (src:Int) (_:Unit) (s:state):Prop:=
  ∀values,graph_dist_model g values s→dijkstra_shortest_dist g src values

theorem edge_body_preserves {g:G} {m src u d:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (acc:Int×partial_map):
    Hoare (EdgeInv g src u d hv tv wv nv acc) (dijkstra_dk_lfs_edge_body hv tv wv nv u d acc)
      (fun r s=>match r with
        | .by_continue a=>EdgeInv g src u d hv tv wv nv a s
        | .by_break M=>LoopInv g src M s):=by
  rcases acc with ⟨e,M⟩
  intro s r t hi hc
  obtain ⟨vs,values,hmodel,hs,hex,hphase⟩:=hi
  rcases hc with hc|hc
  · obtain ⟨a,s1,⟨he,hs1⟩,hr,ht⟩:=hc
    change e= -1 at he
    subst e;subst s1;subst r;subst t
    exact ⟨vs,values,hmodel,hs.1,hex,dijkstra_dk_map_edge_phase_finish_to_loop_phase hm hs hphase⟩
  · obtain ⟨a,s1,⟨hne,hs1⟩,hc⟩:=hc
    subst s1
    have he:edge_index m e:=by
      have hb:=next_chain_target_bounds (dijkstra_dk_phase_chain hphase hne)
      have hn:=hm.2.2.2.2.1.2.2.1
      change Zlength nv=m at hn
      rw [hn] at hb;exact hb
    have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hphase hne) he
    have hb:=dijkstra_dk_map_edge_phase_candidate_bounds hm he hne hs hphase
    rcases hc with hc|hc
    · obtain ⟨a,s2,⟨hcond,hs2⟩,b,s3,hset,M',s4,⟨hmap,hs4⟩,hr,ht⟩:=hc
      subst s2;subst s3;subst s4;subst r;subst t
      have hbetter:d+Znth e wv 0<dist_cell values (Znth e tv 0):=by
        have hh:=hcond.2.2
        rw [graph_state_model_state_distance_cell hmodel hf.target_valid] at hh
        exact hh
      have hnv:=dijkstra_dk_map_edge_phase_relax_neighbor_unvisited hm he hne hs hphase hbetter
      have hsize:graph_has_size g g.vertex_count:=⟨rfl,hm.1.1⟩
      refine ⟨vs,replace_Znth (Znth e tv 0) (d+Znth e wv 0) values,?_,?_,?_,?_⟩
      · exact graph_state_model_replace_Znth_set_state_distance hmodel hf.target_valid hf.target_storage ⟨hb.1,by omega⟩
      · exact dijkstra_dk_map_edge_loop_state_relax_update hm he hne hs hphase hex hbetter hmap
      · exact map_queue_exact_update_or_push hsize hs.1.2.2.2.1 hf.target_storage hf.target_valid hnv hbetter hb hex hmap
      · have hp := dijkstra_dk_map_edge_phase_relax_update hm he hne hs hphase hbetter
        exact hp
    · obtain ⟨a,s2,⟨hcond,hs2⟩,hr,ht⟩:=hc
      subst s2;subst r;subst t
      have hw:0≤Znth e wv 0:=(forward_star_model_edge_bounds hm he).2.2.1
      have hskip:dist_cell values (Znth e tv 0)≤d+Znth e wv 0:=by
        rcases hcond with hh|hh|hh
        · change Znth e wv 0<0 at hh;omega
        · change d>infinity-Znth e wv 0 at hh;omega
        · rw [graph_state_model_state_distance_cell hmodel hf.target_valid] at hh;exact hh
      exact ⟨vs,values,hmodel,dijkstra_dk_map_edge_loop_state_next hm he hs,hex,
        dijkstra_dk_map_edge_phase_skip_update hm he hne hs hphase hskip⟩

theorem edge_loop_preserves {g:G} {m src u d e:Int} {hv tv wv nv:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv):
    Hoare (EdgeInv g src u d hv tv wv nv (e,M)) (dijkstra_dk_lfs_edge_loop hv tv wv nv u d e M) (LoopInv g src):=by
  apply Hoare_repeat_break
  intro acc s r t hi hc
  have hh:=edge_body_preserves (src:=src) (u:=u) (d:=d) hm acc s r t hi hc
  cases r <;> exact hh

theorem loop_empty_post {g:G} {src:Int} {M:partial_map} {s:state}
    (hi:LoopInv g src M s) (he:partial_map_is_empty M):DijkstraPost g src () s:=by
  obtain ⟨vs,values,hmodel,hs,hex,hphase⟩:=hi
  obtain ⟨out,hout,hcorrect⟩:=dijkstra_dk_loop_empty_shortest hs hex hphase he
  intro values' hvalues'
  refine ⟨out,⟨hvalues'.1,hvalues'.2.1,?_⟩,hcorrect⟩
  intro v hv
  rw [hvalues'.2.2 v hv,←hmodel.1.2.2 v hv,hout.2.2 v hv]

theorem loop_body_preserves {g:G} {m src:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (M:partial_map):
    Hoare (LoopInv g src M) (dijkstra_dk_lfs_loop_body hv tv wv nv M)
      (fun r s=>match r with | .by_continue M'=>LoopInv g src M' s | .by_break a=>DijkstraPost g src a s):=by
  intro s r t hi hc
  rcases hc with hc|hc
  · obtain ⟨a,s1,⟨he,hs1⟩,hr,ht⟩:=hc
    subst s1;subst r;subst t
    exact loop_empty_post hi he
  · obtain ⟨a,s1,⟨hne,hs1⟩,⟨⟨M',u⟩,d⟩,s2,⟨hpop,hs2⟩,b,s3,hvisit,Mdone,s4,hedge,hr,ht⟩:=hc
    subst s1;subst s2;subst s3;subst r;subst t
    obtain ⟨vs,values,hmodel,hs,hex,hphase⟩:=hi
    let after:Int→Prop:=fun v=>vs v ∨ v=u
    have ha:visited_set_add vs u after:=fun _=>Iff.rfl
    have hu:vertex_valid g u:=(map_queue_exact_pop_item hex hpop).1
    have hafter:dijkstra_dk_map_after_pop_refines g src hv tv wv nv vs values M' u d (fun _ _=>True):=
      ⟨⟨s,hmodel,fun _ _ _=>True.intro⟩,M,hs,hex,hpop,hphase⟩
    have heinv:EdgeInv g src u d hv tv wv nv (Znth u hv 0,M') (set_state_visited u s):=
      ⟨after,values,graph_state_model_visit_state hmodel hu ha,
        dijkstra_dk_map_after_pop_edge_loop_state hm hu ha hafter,
        (dijkstra_dk_map_after_pop_refines_to_edge_loop hm hu ha hafter).2⟩
    exact edge_loop_preserves hm _ _ _ heinv hedge

theorem dijkstra_dk_program_correct {g:G} {m src:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (hsrc:vertex_valid g src) (hn:nonnegative_edges g)
    (hb:shortest_path_relaxation_bounded g src infinity):
    Hoare (fun s=>s=initial_state src) (dijkstra_dk_lfs_program src hv tv wv nv) (DijkstraPost g src):=by
  intro s a t hs hc
  subst s
  have hg:graph_has_size g g.vertex_count:=⟨rfl,hm.1.1⟩
  have hn0 : 0 < g.vertex_count := by have hv := hsrc; change 0 ≤ src ∧ src < g.vertex_count at hv; omega
  have hi:=initial_dist_values_init ⟨hn0,hm.1.1.2⟩ hsrc
  have he:visited_set_empty (fun _=>False):=fun _=>id
  have hinit:LoopInv g src (singleton_source_map src) (initial_state src):=
    ⟨(fun _=>False),initial_dist_values src,dijkstra_init_dist_graph_state_model_initial hg hsrc he hi,
      dijkstra_dk_initial_loop_state hg hm.1 hsrc hn he hi rfl,
      map_queue_exact_singleton_source hg hsrc he hi,Or.inl ⟨he,hi,hb,rfl⟩⟩
  apply Hoare_repeat_break (dijkstra_dk_lfs_loop_body hv tv wv nv) (LoopInv g src) (DijkstraPost g src) ?_ _ _ _ _ hinit hc
  intro M s r t hi hc
  have hh:=loop_body_preserves (src:=src) hm M s r t hi hc
  cases r <;> exact hh
end
end DijkstraDecreaseKey
