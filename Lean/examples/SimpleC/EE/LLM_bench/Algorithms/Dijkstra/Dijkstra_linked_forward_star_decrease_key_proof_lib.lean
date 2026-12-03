import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_lib
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_math_proof_lib
namespace DijkstraDecreaseKey
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad GraphLib MaxMinLib
open DijkstraGraph (infinity graph_wf E)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
theorem partial_map_add_present_same (M : partial_map) (v k : Int) :
    partial_map_present (partial_map_add M v k) v k := by
  simp only [partial_map_present,partial_map_get,partial_map_add,ite_true]

theorem partial_map_add_present_other {M : partial_map} {v w k q : Int} (h : w ≠ v) :
    partial_map_present (partial_map_add M v k) w q ↔ partial_map_present M w q := by
  simp only [partial_map_present,partial_map_get,partial_map_add,if_neg h]

theorem partial_map_add_present_inv {M : partial_map} {v w k q : Int}
    (h : partial_map_present (partial_map_add M v k) w q) :
    (w=v ∧ q=k) ∨ (w≠v ∧ partial_map_present M w q) := by
  by_cases hw : w=v
  · subst w
    simp only [partial_map_present,partial_map_get,partial_map_add,ite_true,Option.some.injEq] at h
    exact Or.inl ⟨rfl,h.symm⟩
  · exact Or.inr ⟨hw,(partial_map_add_present_other hw).mp h⟩

theorem partial_map_remove_present_iff {M : partial_map} {v w k : Int} :
    partial_map_present (partial_map_remove M v) w k ↔ w≠v ∧ partial_map_present M w k := by
  by_cases h : w=v
  · subst w
    simp [partial_map_present,partial_map_get,partial_map_remove]
  · simp [partial_map_present,partial_map_get,partial_map_remove,h]


theorem map_queue_exact_items_valid {g:G} {vs:Int→Prop} {values:List Int} {M:partial_map}
    (h:map_queue_exact_unvisited_dist g vs values M):map_queue_items_valid g M:=by
  intro v k hp
  have hh:=h.1 v k hp
  exact ⟨hh.1,hh.2.2.2.1,by have hb:=hh.2.2.2.2;omega⟩
theorem map_queue_exact_singleton_source {g:G} {n src:Int} {vs:Int→Prop} {values:List Int}
    (hg:graph_has_size g n) (hsrc:DijkstraLinkedForwardStar.vertex_valid g src)
    (he:visited_set_empty vs) (hi:dijkstra_init_dist n src values):
    map_queue_exact_unvisited_dist g vs values (singleton_source_map src):=by
  have hzero:dist_cell values src=0:=by
    rw [hi.2.2.2.2 src hi.2.2.2.1,if_pos rfl]
  constructor
  · intro v k hp
    rcases partial_map_add_present_inv hp with ⟨rfl,rfl⟩|⟨_,hp⟩
    · exact ⟨hsrc,he v,hzero.symm,by decide,by decide⟩
    · cases hp
  · intro v hv hn hf
    have hb:=(graph_has_size_vertex_valid_bounds hg hv).2
    by_cases heq:v=src
    · subst v;rw [hzero];exact partial_map_add_present_same _ _ _
    · rw [hi.2.2.2.2 v hb,if_neg heq] at hf;omega
theorem map_queue_exact_update_or_push_pre {g:G} {vs:Int→Prop} {values:List Int} {M:partial_map} {v c:Int}
    (hv:DijkstraLinkedForwardStar.vertex_valid g v) (hn:¬vs v) (h:map_queue_exact_unvisited_dist g vs values M)
    (hc:c<dist_cell values v):partial_map_update_or_add_pre M v c:=by
  unfold partial_map_update_or_add_pre update_or_push_pre
  by_cases hf:dist_cell values v<infinity
  · right
    exact ⟨dist_cell values v,h.2 v hv hn hf,by omega⟩
  · left
    change M v=none
    cases hm:M v with
    | none=>rfl
    | some k=>
      have hh:=h.1 v k hm
      exact (hf (hh.2.2.1 ▸ hh.2.2.2.2)).elim
theorem map_queue_exact_update_or_push {g:G} {n:Int} {vs:Int→Prop} {values:List Int} {M M':partial_map} {v c:Int}
    (hg:graph_has_size g n) (hs:vector_shape values) (hv:storage_index v)
    (hvg:DijkstraLinkedForwardStar.vertex_valid g v) (hn:¬vs v) (hc:c<dist_cell values v)
    (hcb:0≤c ∧ c<infinity) (h:map_queue_exact_unvisited_dist g vs values M)
    (hr:dk_map_queue_update_or_push_result_any M M' v c):
    map_queue_exact_unvisited_dist g vs (replace_Znth v c values) M':=by
  obtain ⟨a,b,hr,rfl⟩:=hr
  have hvb:0≤v ∧ v<Zlength values:=by rw [hs];exact hv
  have hsame:dist_cell (replace_Znth v c values) v=c:=Znth_replace_Znth_Same infinity values v c hvb
  have hdiff:∀w,DijkstraLinkedForwardStar.vertex_valid g w→w≠v→dist_cell (replace_Znth v c values) w=dist_cell values w:=by
    intro w hw hne
    have hwb:0≤w ∧ w<Zlength values:=by rw [hs];exact graph_has_size_vertex_valid_storage hg hw
    exact Znth_replace_Znth_Diff infinity values v w c hvb hwb (Ne.symm hne)
  constructor
  · intro w k hp
    rcases partial_map_add_present_inv hp with ⟨rfl,rfl⟩|⟨hne,hp⟩
    · exact ⟨hvg,hn,hsame.symm,hcb⟩
    · have hh:=h.1 w k hp
      exact ⟨hh.1,hh.2.1,by rw [hdiff w hh.1 hne];exact hh.2.2.1,hh.2.2.2⟩
  · intro w hw hn hf
    by_cases he:w=v
    · subst w;rw [hsame];exact partial_map_add_present_same _ _ _
    · rw [hdiff w hw he] at hf ⊢
      exact (partial_map_add_present_other he).mpr (h.2 w hw hn hf)
theorem map_queue_exact_pop_item {g:G} {vs:Int→Prop} {values:List Int} {M M':partial_map} {v d:Int}
    (h:map_queue_exact_unvisited_dist g vs values M) (hr:dk_map_queue_pop_result M M' v d):
    DijkstraLinkedForwardStar.vertex_valid g v ∧ ¬vs v ∧ d=dist_cell values v ∧ 0≤d ∧ d<infinity:=h.1 v d hr.1.1
theorem map_queue_exact_pop_visit {g:G} {before after:Int→Prop} {values:List Int} {M M':partial_map} {v d:Int}
    (h:map_queue_exact_unvisited_dist g before values M) (hr:dk_map_queue_pop_result M M' v d)
    (ha:visited_set_add before v after):map_queue_exact_unvisited_dist g after values M':=by
  rcases hr with ⟨hm,rfl⟩
  constructor
  · intro w k hp
    obtain ⟨hne,hp⟩:=partial_map_remove_present_iff.mp hp
    have hh:=h.1 w k hp
    exact ⟨hh.1,fun ha'=>((ha w).mp ha').elim hh.2.1 hne,hh.2.2⟩
  · intro w hw hn hf
    have hne:w≠v:=fun he=>hn ((ha w).mpr (Or.inr he))
    exact partial_map_remove_present_iff.mpr ⟨hne,h.2 w hw (fun hh=>hn ((ha w).mpr (Or.inl hh))) hf⟩
theorem dijkstra_dk_lfs_initial_to_loop_refines {g:G} {n src:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map} {X:Unit→state→Prop}
    (hg:graph_has_size g n) (hsrc:DijkstraLinkedForwardStar.vertex_valid g src)
    (he:visited_set_empty vs) (hi:dijkstra_init_dist n src values)
    (hp:dk_map_queue_push_result partial_map_empty M src 0)
    (hr:dijkstra_dk_lfs_initial_refines g src hv tv wv nv X):
    dijkstra_dk_map_loop_refines g src hv tv wv nv vs values M X:=by
  change M=singleton_source_map src at hp
  subst M
  obtain ⟨hsafe,hbound⟩:=hr
  refine ⟨?_,map_queue_exact_singleton_source hg hsrc he hi,Or.inl ⟨he,?_,hbound,rfl⟩⟩
  · obtain ⟨s,rfl,h⟩:=hsafe
    exact ⟨initial_state src,dijkstra_init_dist_graph_state_model_initial hg hsrc he hi,h⟩
  · rw [hg.1];exact hi
 theorem dijkstra_dk_initial_loop_state {g:G} {n src:Int} {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hg:graph_has_size g n) (hvalid:graph_wf g) (hsrc:DijkstraLinkedForwardStar.vertex_valid g src)
    (hn:nonnegative_edges g) (he:visited_set_empty vs) (hi:dijkstra_init_dist n src values)
    (hp:dk_map_queue_push_result partial_map_empty M src 0):dijkstra_dk_map_loop_state g src vs values M:=by
  change M=singleton_source_map src at hp
  subst M
  exact ⟨hvalid,hsrc,hn,hi.1,hi.2.1,map_queue_exact_items_valid (map_queue_exact_singleton_source hg hsrc he hi)⟩
 theorem dijkstra_dk_map_loop_refines_empty_to_return {g:G} {src:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map} {X:Unit→state→Prop}
    (he:partial_map_is_empty M) (hr:dijkstra_dk_map_loop_refines g src hv tv wv nv vs values M X):
    safeExec (graph_state_model g vs values) (ret ()) X:=by
  obtain ⟨s,hp,hs⟩:=hr.1
  refine ⟨s,hp,?_⟩
  rintro a t ⟨rfl,rfl⟩
  apply hs () s
  apply (repeat_break_unfold (dijkstra_dk_lfs_loop_body hv tv wv nv) M s () s).mpr
  exact ⟨.by_break (),s,Or.inl ⟨(),s,⟨he,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
 theorem dijkstra_dk_map_loop_refines_pop {g:G} {src:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M M':partial_map} {u d:Int} {X:Unit→state→Prop}
    (hp:dk_map_queue_pop_result M M' u d) (hl:dijkstra_dk_map_loop_state g src vs values M)
    (hr:dijkstra_dk_map_loop_refines g src hv tv wv nv vs values M X):
    dijkstra_dk_map_after_pop_refines g src hv tv wv nv vs values M' u d X:=by
  have hne:¬partial_map_is_empty M:=fun he=>he u d hp.1.1
  refine ⟨?_,M,hl,hr.2.1,hp,hr.2.2⟩
  obtain ⟨s,hp0,hs⟩:=hr.1
  refine ⟨s,hp0,?_⟩
  intro a t hk
  obtain ⟨unit,s1,hvisit,Mnext,s2,hedge,hloop⟩:=hk
  apply hs a t
  apply (repeat_break_unfold (dijkstra_dk_lfs_loop_body hv tv wv nv) M s a t).mpr
  refine ⟨.by_continue Mnext,s2,?_,hloop⟩
  exact Or.inr ⟨(),s,⟨hne,rfl⟩,((M',u),d),s,⟨hp,rfl⟩,unit,s1,hvisit,Mnext,s2,hedge,rfl,rfl⟩
 theorem dijkstra_dk_map_pop_result_bounds {g:G} {n src:Int} {vs:Int→Prop} {values:List Int}
    {M M':partial_map} {u d:Int} (hg:graph_has_size g n)
    (hl:dijkstra_dk_map_loop_state g src vs values M) (hp:dk_map_queue_pop_result M M' u d):
    storage_index u ∧ (0≤u ∧ u<n) ∧ 0≤d ∧ d≤infinity:=by
  have hh:=hl.2.2.2.2.2 u d hp.1.1
  exact ⟨graph_has_size_vertex_valid_storage hg hh.1,(graph_has_size_vertex_valid_bounds hg hh.1).2,hh.2⟩
theorem map_queue_pop_selected_min {g:G} {n:Int} {vs:Int→Prop} {values:List Int} {M M':partial_map} {u d:Int}
    (hg:graph_has_size g n) (hsafe:dist_values_safe values)
    (h:map_queue_exact_unvisited_dist g vs values M) (hp:dk_map_queue_pop_result M M' u d):
    dijkstra_selected_min g vs values u:=by
  classical
  have hu:=map_queue_exact_pop_item h hp
  have hud:cell_as_distance (dist_cell values u)=some d:=by
    rw [←hu.2.2.1]
    simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by have hb:=hu.2.2.2.2;omega : d≠infinity)]
  constructor
  · exact fun hh=>hu.2.1 hh.2
  · intro v hv
    rw [dijkstra_array_state_dist_valid hu.1,hud]
    by_cases hvg:DijkstraLinkedForwardStar.vertex_valid g v
    · have hnv:¬vs v:=fun hh=>hv ⟨hvg,hh⟩
      rw [dijkstra_array_state_dist_valid hvg]
      have hvbound:=hsafe v (graph_has_size_vertex_valid_storage hg hvg)
      by_cases hinf:dist_cell values v=infinity
      · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,hinf,ite_true]
        exact MaxMinLib.Z_op_le_none_r _
      · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg hinf]
        exact hp.1.2 v (dist_cell values v) (h.2 v hvg hnv (by omega))
    · change MaxMinLib.Z_op_le (some d) (if DijkstraLinkedForwardStar.vertex_valid g v then cell_as_distance (dist_cell values v) else none)
      rw [if_neg hvg]
      exact MaxMinLib.Z_op_le_none_r _
 theorem singleton_source_map_pop {src u d:Int} {M:partial_map} (h:dk_map_queue_pop_result (singleton_source_map src) M u d):
    u=src ∧ d=0:=by
  rcases partial_map_add_present_inv h.1.1 with hh|⟨_,hh⟩
  · exact hh
  · cases hh
theorem dijkstra_dk_map_after_pop_refines_to_edge_loop {g:G} {m src:Int} {hv tv wv nv:List Int}
    {before after:Int→Prop} {values:List Int} {M:partial_map} {u d:Int} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (hu:DijkstraLinkedForwardStar.vertex_valid g u)
    (ha:visited_set_add before u after)
    (hr:dijkstra_dk_map_after_pop_refines g src hv tv wv nv before values M u d X):
    dijkstra_dk_map_edge_loop_refines g src u d (Znth u hv 0) hv tv wv nv after values M X:=by
  obtain ⟨hsafe,M0,hl,hex,hpop,hphase⟩:=hr
  have hitem:=map_queue_exact_pop_item hex hpop
  have hchain:=forward_star_head_0_nil_or_chain hm hu
  refine ⟨?_,map_queue_exact_pop_visit hex hpop ha,?_⟩
  · obtain ⟨s,hp,hs⟩:=hsafe
    refine ⟨set_state_visited u s,graph_state_model_visit_state hp hu ha,?_⟩
    intro a t hc
    exact hs a t ⟨(),set_state_visited u s,rfl,hc⟩
  · refine ⟨hitem.2.2.2,?_⟩
    rcases hphase with ⟨he,hi,hbound,hM⟩|⟨hvalid,hbound,hmath⟩
    · have hp':dk_map_queue_pop_result (singleton_source_map src) M u d:=by rwa [←hM]
      obtain ⟨rfl,rfl⟩:=singleton_source_map_pop hp'
      refine Or.inl ⟨?_,hbound,rfl,rfl,hchain,?_⟩
      · intro v
        rw [ha v]
        exact ⟨fun hh=>hh.elim (fun hh=>(he v hh).elim) id,Or.inr⟩
      · exact dijkstra_init_dist_first_step_math_state_empty hu hi (fun e=>forward_star_done_edge_set_head_empty hm hu)
    · refine Or.inr ⟨before,values,hvalid,hbound,ha,hitem.2.2.1,hchain,?_⟩
      have hsize:graph_has_size g g.vertex_count:=⟨rfl,hm.1.1⟩
      exact dijkstra_edge_math_state_empty hu ha hmath
        (map_queue_pop_selected_min hsize hl.2.2.2.2.1 hex hpop)
        (fun e=>forward_star_done_edge_set_head_empty hm hu)
 theorem dijkstra_dk_map_after_pop_edge_loop_state {g:G} {m src:Int} {hv tv wv nv:List Int}
    {before after:Int→Prop} {values:List Int} {M:partial_map} {u d:Int} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (hu:DijkstraLinkedForwardStar.vertex_valid g u)
    (ha:visited_set_add before u after)
    (hr:dijkstra_dk_map_after_pop_refines g src hv tv wv nv before values M u d X):
    dijkstra_dk_map_edge_loop_state g src after u d (Znth u hv 0) values M:=by
  obtain ⟨_,M0,hl,hex,hpop,_⟩:=hr
  have hitem:=map_queue_exact_pop_item hex hpop
  refine ⟨⟨hl.1,hl.2.1,hl.2.2.1,hl.2.2.2.1,hl.2.2.2.2.1,?_⟩,hu,hitem.2.2.1.symm,
    forward_star_head_0_lower_bound hm hu⟩
  exact map_queue_exact_items_valid (map_queue_exact_pop_visit hex hpop ha)
theorem heap_pos_consistent_empty (n : Int) (hn : 0 ≤ n) :
    heap_pos_consistent [] (repeat_Z absent n) n 0 := by
  refine ⟨hn,?_,?_,?_,?_⟩
  · simp only [repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]
  · intro i hi; omega
  · intro i hi; omega
  · intro v hv
    left
    exact Znth_repeat_lt absent n.toNat v absent (by
      simpa only [Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hv)

theorem heap_representation_empty (n : Int) (hn : 0 ≤ n) :
    heap_representation partial_map_empty [] [] (repeat_Z absent n) n 0 := by
  refine ⟨by omega,by decide,⟨rfl,rfl,?_,?_,?_⟩,?_,heap_pos_consistent_empty n hn⟩
  · intro i j hi; omega
  · intro i hi; omega
  · intro v k h; cases h
  · intro c hc; omega

theorem dijkstra_dk_phase_current_shortest {g:G} {src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hg:graph_wf g) (hn:nonnegative_edges g) (hu:vertex_valid g u)
    (h:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M):
    min_value_weight_epath (P:=DijkstraGraph.PathData) g src u (some d) ∧ shortest_path_relaxation_bounded g src infinity:=by
  rcases h with ⟨hfinite,hboot|hnormal⟩
  · obtain ⟨_,hb,hu_eq,hd_eq,_,_⟩:=hboot
    subst u;subst d
    exact ⟨GraphLib.examples.dijkstra.min_value_weight_epath_refl g (P:=DijkstraGraph.PathData) (weight_nonneg:=hn) src,hb⟩
  · obtain ⟨before,base,_,hb,_,hd,_,hm⟩:=hnormal
    have hh:=GraphLib.examples.dijkstra.dijkstra_greedy_choice_correct g (P:=DijkstraGraph.PathData)
      (g_valid:=hg) (weight_nonneg:=hn) u (dijkstra_array_state g before base).visited
      (dijkstra_array_state g before base).dist hm.2.1.2.1 hm.2.2.1
    rw [dijkstra_array_state_dist_valid hu,←hd] at hh
    have he:cell_as_distance d=some d:=by
      simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by omega : d≠infinity)]
    exact ⟨he ▸ hh,hb⟩
 theorem dijkstra_dk_phase_chain {g:G} {src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (h:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M) (he:e≠ -1):
    next_chain nv (Znth u hv (-1)) e:=by
  rcases h.2 with ⟨_,_,hu,_,hc,_⟩|⟨_,_,_,_,_,_,hc,_⟩
  · rw [hu];exact hc.resolve_left he
  · exact hc.resolve_left he
 theorem dijkstra_dk_map_edge_phase_candidate_bounds {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M):
    0≤d+Znth e wv 0 ∧ d+Znth e wv 0<infinity:=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hp hne) he
  have hshort:=dijkstra_dk_phase_current_shortest hm.1 hs.1.2.2.1 hs.2.1 hp
  exact hshort.2 u (Znth e tv 0) (u,Znth e tv 0) d (Znth e wv 0) hs.2.1 hf.target_valid hf.step hshort.1 hf.weight
 theorem dijkstra_dk_map_edge_phase_relax_update {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M)
    (hbetter:d+Znth e wv 0<dist_cell values (Znth e tv 0)):
    dijkstra_dk_map_edge_phase_state g src u d (Znth e nv 0) hv tv wv nv vs (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) M:=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hp hne) he
  have hb:=dijkstra_dk_map_edge_phase_candidate_bounds hm he hne hs hp
  have hsubset:∀a,forward_star_done_edge_set hv tv wv nv u e a→∃v,step_aux g a u v:=by
    intro a ha
    exact (forward_star_outgoing_edge_set_equiv_step_aux hm hs.2.1).mp ha.1
  have hvne:Znth e tv 0≠u:=by
    intro hh
    have hhstep:=hf.step
    rw [hh] at hhstep
    exact GraphLib.no_self_loop g _ u hm.1 hhstep
  refine ⟨hp.1,?_⟩
  rcases hp.2 with ⟨hvs,hbound,hu,hd,hchain,hfirst⟩|⟨before,base,hvalid,hbound,hadd,hbase,hchain,hmath⟩
  · subst u;subst d
    refine Or.inl ⟨hvs,hbound,rfl,rfl,hf.next_chain,?_⟩
    apply dijkstra_first_step_math_state_done_equiv (fun a=>(hf.done_update a).symm)
    apply dijkstra_first_step_invariant_add_edge
      (new:=dijkstra_array_state g (source_visited_set src) (replace_Znth (Znth e tv 0) (0+Znth e wv 0) values))
      hsubset hf.not_done hf.step hvne hfirst (fun _=>Iff.rfl)
      (dijkstra_array_state_dist_replace_other hf.target_storage (Ne.symm hvne))
    · rw [dijkstra_array_state_dist_replace_same hs.1.2.2.2.1 hf.target_valid hf.target_storage hb.2,hf.weight,Int.zero_add]
    · intro v hv
      exact dijkstra_array_state_dist_replace_other hf.target_storage hv
  · refine Or.inr ⟨before,base,hvalid,hbound,hadd,hbase,hf.next_chain,?_⟩
    apply dijkstra_edge_math_state_done_equiv (fun a=>(hf.done_update a).symm)
    exact dijkstra_edge_math_state_relax_update hm.1 hs.1.2.2.2.1 hf.target_storage hbase.symm hp.1.2 hb.2 rfl
      hf.weight hbetter hsubset hf.not_done hf.step hmath
theorem dijkstra_dk_map_edge_phase_relax_neighbor_unvisited {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M)
    (hbetter:d+Znth e wv 0<dist_cell values (Znth e tv 0)):¬vs (Znth e tv 0):=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hp hne) he
  have hvne:Znth e tv 0≠u:=by
    intro hh
    have ht:=hf.step;rw [hh] at ht
    exact GraphLib.no_self_loop g _ u hm.1 ht
  intro hvisited
  rcases hp.2 with ⟨hvs,_,hu,_,_,_⟩|⟨before,base,hvalid,_,hadd,hbase,_,hmath⟩
  · exact hvne (((hvs _).mp hvisited).trans hu.symm)
  · have hbefore:before (Znth e tv 0):=((hadd _).mp hvisited).resolve_right hvne
    have hbaseold:=dijkstra_edge_math_state_no_done_target_dist_base hf.not_done hvne hf.step hmath
    change (dijkstra_array_state g vs values).dist (Znth e tv 0)=(dijkstra_array_state g before base).dist (Znth e tv 0) at hbaseold
    have hle:=GraphLib.examples.dijkstra.dijkstra_visited_keep g (P:=DijkstraGraph.PathData)
      u (Znth e tv 0) (dijkstra_array_state g before base).visited (u,Znth e tv 0)
      (dijkstra_array_state g before base).dist (hmath.2.1.1 _ ⟨hf.target_valid,hbefore⟩).1
      (hmath.2.1.2.1 u hmath.2.2.1.1) hf.step
    rw [←hbaseold,dijkstra_array_state_dist_valid hf.target_valid,dijkstra_array_state_dist_valid hs.2.1,←hbase,hf.weight] at hle
    have hd:cell_as_distance d=some d:=by
      simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by have hb:=hp.1.2;omega : d≠infinity)]
    rw [hd] at hle
    exact cell_strict_not_le hbetter hle
 theorem dijkstra_dk_map_edge_phase_skip_update {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M)
    (hskip:dist_cell values (Znth e tv 0)≤d+Znth e wv 0):
    dijkstra_dk_map_edge_phase_state g src u d (Znth e nv 0) hv tv wv nv vs values M:=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hp hne) he
  have hb:=dijkstra_dk_map_edge_phase_candidate_bounds hm he hne hs hp
  have hsubset:∀a,forward_star_done_edge_set hv tv wv nv u e a→∃v,step_aux g a u v:=by
    intro a ha;exact (forward_star_outgoing_edge_set_equiv_step_aux hm hs.2.1).mp ha.1
  have hvne:Znth e tv 0≠u:=by
    intro hh
    have ht:=hf.step;rw [hh] at ht
    exact GraphLib.no_self_loop g _ u hm.1 ht
  refine ⟨hp.1,?_⟩
  rcases hp.2 with ⟨hvs,hbound,hu,hd,hchain,hfirst⟩|⟨before,base,hvalid,hbound,hadd,hbase,hchain,hmath⟩
  · subst u;subst d
    have hnone:=hfirst.2.2.2 (Znth e tv 0) hvne (fun a ha ht=>dijkstra_done_no_same_target hf.not_done hf.step ha ht)
    rw [dijkstra_array_state_dist_valid hf.target_valid] at hnone
    have hinf:dist_cell values (Znth e tv 0)=infinity:=(cell_as_distance_eq_none_iff _).mp hnone
    omega
  · refine Or.inr ⟨before,base,hvalid,hbound,hadd,hbase,hf.next_chain,?_⟩
    apply dijkstra_edge_math_state_done_equiv (fun a=>(hf.done_update a).symm)
    exact dijkstra_edge_math_state_relax_skip hm.1 hbase.symm hp.1.2 hb.2 rfl hf.weight hskip hsubset hf.not_done hf.step hmath
theorem dijkstra_dk_map_edge_phase_finish_to_loop_phase {g:G} {m src u d:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d (-1) values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d (-1) hv tv wv nv vs values M):
    dijkstra_dk_map_loop_phase_state g src vs values M:=by
  apply Or.inr
  rcases hp.2 with ⟨hvs,hbound,hu,hd,hchain,hfirst⟩|⟨before,base,hvalid,hbound,hadd,hbase,hchain,hmath⟩
  · subst u;subst d
    have heq:vs=source_visited_set src:=funext (fun v=>propext (hvs v))
    refine ⟨fun v hv=>(hvs v).mp hv ▸ hs.2.1,hbound,?_⟩
    rw [heq]
    exact dijkstra_first_step_full_done_to_math hm.1 hs.2.1 hs.1.2.2.1
      (dijkstra_first_step_math_state_done_equiv (fun a=>forward_star_done_edge_set_minus_one_equiv_step_aux hm hs.2.1) hfirst)
  · refine ⟨?_,hbound,dijkstra_edge_math_state_full_done_to_math hm.1 hs.1.2.2.1
      (fun a=>forward_star_done_edge_set_minus_one_equiv_step_aux hm hs.2.1) hmath⟩
    intro v hv
    rcases (hadd v).mp hv with hv|he
    · exact hvalid v hv
    · exact he ▸ hs.2.1
 theorem dijkstra_dk_map_edge_loop_refines_break_to_loop {g:G} {m src u d:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (hs:dijkstra_dk_map_edge_loop_state g src vs u d (-1) values M)
    (hr:dijkstra_dk_map_edge_loop_refines g src u d (-1) hv tv wv nv vs values M X):
    dijkstra_dk_map_loop_refines g src hv tv wv nv vs values M X:=by
  refine ⟨?_,hr.2.1,dijkstra_dk_map_edge_phase_finish_to_loop_phase hm hs hr.2.2⟩
  obtain ⟨s,hp,hsafe⟩:=hr.1
  refine ⟨s,hp,?_⟩
  intro a t hc
  apply hsafe a t
  refine ⟨M,s,?_,hc⟩
  apply (repeat_break_unfold (dijkstra_dk_lfs_edge_body hv tv wv nv u d) (-1,M) s M s).mpr
  exact ⟨.by_break M,s,Or.inl ⟨(),s,⟨rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
theorem dijkstra_dk_loop_empty_shortest {g:G} {src:Int} {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hs:dijkstra_dk_map_loop_state g src vs values M) (hex:map_queue_exact_unvisited_dist g vs values M)
    (hp:dijkstra_dk_map_loop_phase_state g src vs values M) (he:partial_map_is_empty M):
    dijkstra_shortest_dist g src values:=by
  classical
  rcases hp with ⟨_,_,_,rfl⟩|⟨hvvalid,_,hmath⟩
  · exact (he src 0 (partial_map_add_present_same _ _ _)).elim
  · refine ⟨dijkstra_array_state g vs values,(dijkstra_array_state_model hs.2.2.2.1 hs.2.2.2.2.1).1,?_⟩
    intro v hv
    have hvvalid:vertex_valid g v:=dijkstra_reachable_vertex_valid hs.2.1 hv
    by_cases hvis:(dijkstra_array_state g vs values).visited v
    · exact (hmath.1 v hvis).1
    · obtain ⟨es,hpath⟩:=reachable_valid_epath (P:=DijkstraGraph.PathData) g src v hv
      obtain ⟨front,pre,suf,hpre,hfront,hsuf,hpathsplit⟩:=
        is_epath_through_vset_greedy_cut (g_valid:=hs.1) src es v (dijkstra_array_state g vs values).visited hpath hvis
      have hfvalid:vertex_valid g front:=dijkstra_reachable_vertex_valid hs.2.1 (valid_epath_reachable g src pre front hpre.1)
      obtain ⟨w,hw⟩:=dijkstra_valid_epath_weight_some hpre.1
      have hbound:=GraphLib.LeanSupport.option_minimum_bound (hmath.2.1 front hfront) pre hpre
      rw [hw,dijkstra_array_state_dist_valid hfvalid] at hbound
      have hnot:dist_cell values front≠infinity:=by
        intro hcell
        rw [hcell] at hbound
        exact hbound
      have hsize:graph_has_size g g.vertex_count:=⟨rfl,hs.1.1⟩
      have hsafe:=hs.2.2.2.2.1 front (graph_has_size_vertex_valid_storage hsize hfvalid)
      have hnvs:¬vs front:=fun hh=>hfront ⟨hfvalid,hh⟩
      exact (he front (dist_cell values front) (hex.2 front hfvalid hnvs (by omega))).elim
theorem dijkstra_dk_map_edge_loop_refines_relax_to_after_relax {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hr:dijkstra_dk_map_edge_loop_refines g src u d e hv tv wv nv vs values M X)
    (hbetter:d+Znth e wv 0<dist_cell values (Znth e tv 0)):
    dijkstra_dk_map_after_relax_refines g src u d e (Znth e tv 0) (d+Znth e wv 0)
      hv tv wv nv vs (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) M X:=by
  let v:=Znth e tv 0
  let c:=d+Znth e wv 0
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hr.2.2 hne) he
  have hb:=dijkstra_dk_map_edge_phase_candidate_bounds hm he hne hs hr.2.2
  have hnv:=dijkstra_dk_map_edge_phase_relax_neighbor_unvisited hm he hne hs hr.2.2 hbetter
  have hphase:=dijkstra_dk_map_edge_phase_relax_update hm he hne hs hr.2.2 hbetter
  have hw:=forward_star_model_edge_bounds hm he
  have hsize:graph_has_size g g.vertex_count:=⟨rfl,hm.1.1⟩
  refine ⟨?_,?_⟩
  · obtain ⟨s,hp,hsafe⟩:=hr.1
    refine ⟨set_state_distance v c s,
      graph_state_model_replace_Znth_set_state_distance hp hf.target_valid hf.target_storage ⟨hb.1,by omega⟩,?_⟩
    intro a t hc
    obtain ⟨M',s1,⟨hmap,hs1⟩,hcont⟩:=hc
    subst s1
    obtain ⟨Mdone,mid,hinner,houter⟩:=hcont
    apply hsafe a t
    refine ⟨Mdone,mid,?_,houter⟩
    apply (repeat_break_unfold (dijkstra_dk_lfs_edge_body hv tv wv nv u d) (e,M) s Mdone mid).mpr
    refine ⟨.by_continue (Znth e nv 0,M'),set_state_distance v c s,?_,hinner⟩
    apply Or.inr
    refine ⟨(),s,⟨hne,rfl⟩,Or.inl ?_⟩
    refine ⟨(),s,⟨⟨hw.2.2.1,by change d≤infinity-Znth e wv 0;omega,?_⟩,rfl⟩,(),set_state_distance v c s,rfl,M',set_state_distance v c s,⟨hmap,rfl⟩,rfl,rfl⟩
    rw [graph_state_model_state_distance_cell hp hf.target_valid]
    exact hbetter
  · intro M' hmap
    exact ⟨map_queue_exact_update_or_push hsize hs.1.2.2.2.1 hf.target_storage hf.target_valid hnv hbetter hb hr.2.1 hmap,hphase⟩
 theorem dijkstra_dk_map_after_relax_refines_update_to_edge_loop {g:G} {src u d e v c:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M M':partial_map} {X:Unit→state→Prop}
    (hr:dijkstra_dk_map_after_relax_refines g src u d e v c hv tv wv nv vs values M X)
    (hm:dk_map_queue_update_or_push_result_any M M' v c):
    dijkstra_dk_map_edge_loop_refines g src u d (Znth e nv 0) hv tv wv nv vs values M' X:=by
  refine ⟨?_,(hr.2 M' hm).1,(hr.2 M' hm).2⟩
  obtain ⟨s,hp,hs⟩:=hr.1
  exact ⟨s,hp,fun a t hc=>hs a t ⟨M',s,⟨hm,rfl⟩,hc⟩⟩
 theorem dijkstra_dk_map_edge_loop_refines_no_relax_to_next {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hr:dijkstra_dk_map_edge_loop_refines g src u d e hv tv wv nv vs values M X)
    (hskip:dist_cell values (Znth e tv 0)≤d+Znth e wv 0):
    dijkstra_dk_map_edge_loop_refines g src u d (Znth e nv 0) hv tv wv nv vs values M X:=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hr.2.2 hne) he
  refine ⟨?_,hr.2.1,dijkstra_dk_map_edge_phase_skip_update hm he hne hs hr.2.2 hskip⟩
  obtain ⟨s,hp,hsafe⟩:=hr.1
  refine ⟨s,hp,?_⟩
  intro a t hc
  obtain ⟨Mdone,mid,hinner,houter⟩:=hc
  apply hsafe a t
  refine ⟨Mdone,mid,?_,houter⟩
  apply (repeat_break_unfold (dijkstra_dk_lfs_edge_body hv tv wv nv u d) (e,M) s Mdone mid).mpr
  refine ⟨.by_continue (Znth e nv 0,M),s,?_,hinner⟩
  apply Or.inr
  refine ⟨(),s,⟨hne,rfl⟩,Or.inr ⟨(),s,⟨Or.inr (Or.inr ?_),rfl⟩,rfl,rfl⟩⟩
  rw [graph_state_model_state_distance_cell hp hf.target_valid]
  exact hskip
theorem dijkstra_dk_map_edge_loop_state_relax_update {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M M':partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M)
    (hex:map_queue_exact_unvisited_dist g vs values M)
    (hbetter:d+Znth e wv 0<dist_cell values (Znth e tv 0))
    (hmap:dk_map_queue_update_or_push_result_any M M' (Znth e tv 0) (d+Znth e wv 0)):
    dijkstra_dk_map_edge_loop_state g src vs u d (Znth e nv 0) (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) M':=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hp hne) he
  have hb:=dijkstra_dk_map_edge_phase_candidate_bounds hm he hne hs hp
  have hnv:=dijkstra_dk_map_edge_phase_relax_neighbor_unvisited hm he hne hs hp hbetter
  have hsize:graph_has_size g g.vertex_count:=⟨rfl,hm.1.1⟩
  have hx:=map_queue_exact_update_or_push hsize hs.1.2.2.2.1 hf.target_storage hf.target_valid hnv hbetter hb hex hmap
  refine ⟨⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,?_,?_,map_queue_exact_items_valid hx⟩,hs.2.1,?_,?_⟩
  · unfold vector_shape;rw [Zlength_replace_Znth];exact hs.1.2.2.2.1
  · exact dist_values_safe_replace_Znth hs.1.2.2.2.1 hs.1.2.2.2.2.1 hf.target_storage ⟨hb.1,by omega⟩
  · have hne':u≠Znth e tv 0:=by
      intro hh
      have ht:=hf.step;rw [←hh] at ht
      exact GraphLib.no_self_loop g _ u hm.1 ht
    rw [dist_cell_replace_Znth_diff hs.1.2.2.2.1 hf.target_storage hf.u_storage hne']
    exact hs.2.2.1
  · rcases hf.next_chain with hh|hh
    · omega
    · have hb:=next_chain_target_bounds hh;omega
 theorem dijkstra_dk_map_edge_loop_state_next {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M):
    dijkstra_dk_map_edge_loop_state g src vs u d (Znth e nv 0) values M:=by
  refine ⟨hs.1,hs.2.1,hs.2.2.1,?_⟩
  rcases forward_star_model_next_case_0 hm he with hh|hh
  · omega
  · have hb:=hh.1;omega
end DijkstraDecreaseKey
