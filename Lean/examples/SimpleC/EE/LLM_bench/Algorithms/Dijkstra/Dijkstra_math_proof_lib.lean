import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_common_proof_lib
namespace DijkstraLinkedForwardStar
open AUXLib GraphLib DijkstraGraph MaxMinLib GraphLib.LeanSupport GraphLib.examples.dijkstra
set_option maxHeartbeats 1200000
set_option linter.unusedVariables false
private theorem first_step_restricted_last {g:G} {src v:Int} {s:state} {es:List E}
    (he:∀w,s.visited w↔w=src) (hv:v≠src)
    (hp:is_epath_through_vset (P:=PathData) g src es v s.visited):
    ∃qs e,es=qs++[e] ∧ valid_epath (P:=PathData) g src qs src ∧ step_aux g e src v:=by
  rcases valid_epath_inv_n1 g src es v hp.1 with ⟨heq,_⟩|⟨qs,u,e,heq,hqs,hs⟩
  · exact (hv heq.symm).elim
  · have hu:u=src:=by
      by_cases hn:qs=[]
      · subst qs;exact (valid_epath_nil_inv g src u hqs).symm
      · exact (he u).mp (hp.2 qs [e] u hn (List.cons_ne_nil _ _) heq hqs)
    subst u
    exact ⟨qs,e,heq,hqs,hs⟩
theorem first_step_full_done_to_math_state {g:G} {src:Int} {s:state}
    (hg:graph_wf g) (hsrc:vertex_valid g src) (hn:nonnegative_edges g)
    (h:dijkstra_first_step_invariant g src (fun e=>∃v,step_aux g e src v) s):
    dijkstra_visited_dist_final g src s ∧ dijkstra_unvisited_dist_optimal g src s ∧ dijkstra_visited_le_unvisited s:=by
  classical
  rcases h with ⟨he,hzero,hd,hnone⟩
  refine ⟨?_,?_,?_⟩
  · intro v hv
    have heq: v=src:=(he v).mp hv
    subst v;rw [hzero]
    exact ⟨min_value_weight_epath_refl g (P:=PathData) (weight_nonneg:=hn) src,
      min_value_weight_epath_in_vset_refl g (P:=PathData) (weight_nonneg:=hn) src s.visited⟩
  · intro v hv
    have hneq:v≠src:=fun hh=>hv ((he v).mpr hh)
    apply option_minimum_intro
    · intro es hp
      obtain ⟨qs,e,rfl,hqs,hstep⟩:=first_step_restricted_last he hneq hp
      rw [hd v e hneq ⟨v,hstep⟩ hstep,epath_weight_app_assoc,epath_weight_single]
      have hb:=non_neg_epath g (P:=PathData) (weight_nonneg:=hn) src qs src hqs
      simpa only [Z_op_plus_O_l] using Z_op_plus_mono _ _ _ _ hb (Z_op_le_refl (weight g e))
    · intro hfinite
      by_cases hex:∃e,step_aux g e src v
      · obtain ⟨e,hs⟩:=hex
        exact ⟨[e],is_epath_through_vset_single g src v e s.visited hs,
          (epath_weight_single (g:=g) e).trans (hd v e hneq ⟨v,hs⟩ hs).symm⟩
      · exact (hfinite (hnone v hneq (fun e _ hs=>hex ⟨e,hs⟩))).elim
  · intro u v hu hv
    have heq:u=src:=(he u).mp hu
    subst u;rw [hzero]
    have hneq:v≠src:=fun hh=>hv ((he v).mpr hh)
    by_cases hex:∃e,step_aux g e src v
    · obtain ⟨e,hs⟩:=hex
      rw [hd v e hneq ⟨v,hs⟩ hs]
      exact hn e
    · rw [hnone v hneq (fun e _ hs=>hex ⟨e,hs⟩)]
      exact Z_op_le_none_r _
theorem dijkstra_first_step_full_done_to_math {g:G} {src:Int} {vs:Int→Prop} {values:List Int}
    (hg:graph_wf g) (hsrc:vertex_valid g src) (hn:nonnegative_edges g)
    (h:dijkstra_first_step_invariant g src (fun e=>∃v,step_aux g e src v) (dijkstra_array_state g vs values)):
    dijkstra_math_invariant g src vs values:=first_step_full_done_to_math_state hg hsrc hn h
theorem relax_full_done_to_math_state {g:G} {src u:Int} {s0 s:state}
    (hg:graph_wf g) (hn:nonnegative_edges g)
    (hfinal:dijkstra_visited_dist_final g src s0)
    (hopt:dijkstra_unvisited_dist_optimal g src s0) (hcross:dijkstra_visited_le_unvisited s0)
    (hmin:min_object_of_subset Z_op_le (fun v=>¬s0.visited v) s0.dist u)
    (h:dijkstra_relax_step_invariant g u (set_state_visited u s0) (fun e=>∃v,step_aux g e u v) s):
    dijkstra_visited_dist_final g src s ∧ dijkstra_unvisited_dist_optimal g src s ∧ dijkstra_visited_le_unvisited s:=by
  classical
  rcases h with ⟨he,hdu,hd,hnone⟩
  change s.dist u=s0.dist u at hdu
  have hvset:s.visited=Sets.union s0.visited (Sets.singleton u):=by
    funext v
    apply propext
    change s.visited v↔s0.visited v ∨ u=v
    simpa only [set_state_visited,eq_comm] using he v
  have hold:∀v,s0.visited v→s.dist v=s0.dist v:=by
    intro v hv
    have hne:v≠u:=fun he=>hmin.1 (he ▸ hv)
    by_cases hex:∃e,step_aux g e u v
    · obtain ⟨e,hs⟩:=hex
      have hh:=hd v e hne ⟨v,hs⟩ hs
      change s.dist v=Z_op_min (s0.dist v) (Z_op_plus (s0.dist u) (weight g e)) at hh
      rw [hh]
      exact Z_op_le_min_l _ _ (dijkstra_visited_keep g u v s0.visited e s0.dist (hfinal v hv).1 (hopt u hmin.1) hs)
    · exact hnone v hne (fun e _ hs=>hex ⟨e,hs⟩)
  have hfinal':dijkstra_visited_dist_final g src s:=by
    intro v hv
    rcases (he v).mp hv with hv|hvu
    · rw [hold v hv]
      refine ⟨(hfinal v hv).1,?_⟩
      apply option_minimum_intro
      · intro es hp
        exact option_minimum_bound (hfinal v hv).1 es hp.1
      · intro hfinite
        obtain ⟨es,hp,hw⟩:=option_minimum_witness (hfinal v hv).2 hfinite
        exact ⟨es,is_epath_through_vset_subset g src es v s0.visited s.visited hp
          (fun w hw=>(he w).mpr (Or.inl hw)),hw⟩
    · subst v
      rw [hdu]
      refine ⟨dijkstra_greedy_choice_correct g (P:=PathData) (g_valid:=hg) (weight_nonneg:=hn) u s0.visited s0.dist hopt hmin,?_⟩
      rw [hvset]
      exact (GraphLib.examples.floyd.floyd_warshall_update_end (g_valid:=hg)
        (non_neg_loop:=fun v es hp=>non_neg_epath g (P:=PathData) (weight_nonneg:=hn) v es v hp)
        s0.visited src u (s0.dist u)).mp (hopt u hmin.1)
  refine ⟨hfinal',?_,?_⟩
  · intro v hv
    have hnv:¬s0.visited v:=fun hh=>hv ((he v).mpr (Or.inl hh))
    have hne:v≠u:=fun hh=>hv ((he v).mpr (Or.inr hh))
    rw [hvset]
    by_cases hex:∃e,step_aux g e u v
    · obtain ⟨e,hs⟩:=hex
      have hh:=hd v e hne ⟨v,hs⟩ hs
      change s.dist v=Z_op_min (s0.dist v) (Z_op_plus (s0.dist u) (weight g e)) at hh
      rw [hh]
      exact dijkstra_relax_edge_correct g (P:=PathData) (g_valid:=hg) (weight_nonneg:=hn)
        u v e s0.visited s0.dist hfinal hopt hcross hmin.1 hnv hs
    · change min_value_weight_epath_in_vset (P:=PathData) g src v (Sets.union s0.visited (Sets.singleton u)) (s.dist v)
      rw [hnone v hne (fun e _ hs=>hex ⟨e,hs⟩)]
      exact dijkstra_relax_edge_correct' g (P:=PathData) (g_valid:=hg) (weight_nonneg:=hn)
        u v s0.visited s0.dist hfinal hopt hcross hmin.1 hnv hex
  · intro x y hx hy
    have hny:¬s0.visited y:=fun hh=>hy ((he y).mpr (Or.inl hh))
    have hne:y≠u:=fun hh=>hy ((he y).mpr (Or.inr hh))
    have hbound:Z_op_le (s0.dist u) (s.dist y):=by
      by_cases hex:∃e,step_aux g e u y
      · obtain ⟨e,hs⟩:=hex
        have hh:=hd y e hne ⟨y,hs⟩ hs
        change s.dist y=Z_op_min (s0.dist y) (Z_op_plus (s0.dist u) (weight g e)) at hh
        rw [hh]
        apply Z_op_le_min_imply
        · exact hmin.2 y hny
        · simpa only [Z_op_plus_O_r] using Z_op_plus_mono _ _ _ _ (Z_op_le_refl (s0.dist u)) (hn e)
      · rw [hnone y hne (fun e _ hs=>hex ⟨e,hs⟩)]
        exact hmin.2 y hny
    rcases (he x).mp hx with hx|rfl
    · rw [hold x hx]
      exact Z_op_le_trans _ _ _ (hcross x u hx hmin.1) hbound
    · rw [hdu];exact hbound
theorem dijkstra_done_no_same_target {g:G} {u neighbor:Int} {done:E→Prop} {edge e:E}
    (hnot:¬done edge) (hedge:step_aux g edge u neighbor) (hd:done e):¬step_aux g e u neighbor:=by
  intro hs
  exact hnot (hs.1.trans hedge.1.symm ▸ hd)
theorem dijkstra_first_step_invariant_add_edge {g:G} {u neighbor:Int} {done:E→Prop} {old new:state} {edge:E}
    (hsubset:∀e,done e→∃v,step_aux g e u v) (hnot:¬done edge) (hedge:step_aux g edge u neighbor)
    (hne:neighbor≠u) (h:dijkstra_first_step_invariant g u done old)
    (hv:∀v,new.visited v↔old.visited v) (hu:new.dist u=old.dist u)
    (ht:new.dist neighbor=weight g edge) (ho:∀v,v≠neighbor→new.dist v=old.dist v):
    dijkstra_first_step_invariant g u (fun e=>done e ∨ e=edge) new:=by
  refine ⟨fun v=>(hv v).trans (h.1 v),hu.trans h.2.1,?_,?_⟩
  · intro v e hnu hd hs
    rcases hd with hd|rfl
    · have hvn:v≠neighbor:=by
        intro he;subst v
        exact dijkstra_done_no_same_target hnot hedge hd hs
      rw [ho v hvn]
      exact h.2.2.1 v e hnu hd hs
    · have he:v=neighbor:=(Prod.mk.inj (hs.1.symm.trans hedge.1)).2
      subst v;exact ht
  · intro v hnu hnone
    have hvn:v≠neighbor:=by
      intro he;subst v
      exact hnone edge (Or.inr rfl) hedge
    rw [ho v hvn]
    exact h.2.2.2 v hnu (fun e hd hs=>hnone e (Or.inl hd) hs)
theorem dijkstra_relax_step_invariant_add_edge {g:G} {u neighbor:Int} {done:E→Prop} {old new:state} {edge:E} {s0:state}
    (hsubset:∀e,done e→∃v,step_aux g e u v) (hnot:¬done edge) (hedge:step_aux g edge u neighbor)
    (hne:neighbor≠u) (h:dijkstra_relax_step_invariant g u s0 done old)
    (hv:∀v,new.visited v↔old.visited v) (hu:new.dist u=old.dist u)
    (ht:new.dist neighbor=Z_op_min (s0.dist neighbor) (Z_op_plus (s0.dist u) (weight g edge))) (ho:∀v,v≠neighbor→new.dist v=old.dist v):
    dijkstra_relax_step_invariant g u s0 (fun e=>done e ∨ e=edge) new:=by
  refine ⟨fun v=>(hv v).trans (h.1 v),hu.trans h.2.1,?_,?_⟩
  · intro v e hnu hd hs
    rcases hd with hd|rfl
    · have hvn:v≠neighbor:=by
        intro he;subst v
        exact dijkstra_done_no_same_target hnot hedge hd hs
      rw [ho v hvn]
      exact h.2.2.1 v e hnu hd hs
    · have he:v=neighbor:=(Prod.mk.inj (hs.1.symm.trans hedge.1)).2
      subst v;exact ht
  · intro v hnu hnone
    have hvn:v≠neighbor:=by
      intro he;subst v
      exact hnone edge (Or.inr rfl) hedge
    rw [ho v hvn]
    exact h.2.2.2 v hnu (fun e hd hs=>hnone e (Or.inl hd) hs)
theorem dijkstra_array_state_visit {g:G} {before after:Int→Prop} {values:List Int} {u:Int}
    (hu:vertex_valid g u) (ha:visited_set_add before u after):
    dijkstra_array_state g after values=set_state_visited u (dijkstra_array_state g before values):=by
  apply congrArg₂ state.mk
  · funext v
    apply propext
    change (vertex_valid g v ∧ after v)↔(vertex_valid g v ∧ before v) ∨ v=u
    rw [ha v]
    constructor
    · rintro ⟨hv,hb|he⟩
      · exact Or.inl ⟨hv,hb⟩
      · exact Or.inr he
    · rintro (⟨hv,hb⟩|he)
      · exact ⟨hv,Or.inl hb⟩
      · exact ⟨he ▸ hu,Or.inr he⟩
  · rfl
 theorem dijkstra_init_dist_first_step_math_state_empty {g:G} {src:Int} {values:List Int} {done:E→Prop}
    (hsrc:vertex_valid g src) (hi:dijkstra_init_dist g.vertex_count src values) (hdone:∀e,¬done e):
    dijkstra_first_step_math_state g src done values:=by
  refine ⟨?_,?_,?_,?_⟩
  · intro v
    change (vertex_valid g v ∧ v=src)↔v=src
    exact ⟨And.right,fun hh=>⟨hh ▸ hsrc,hh⟩⟩
  · rw [dijkstra_array_state_dist_valid hsrc,hi.2.2.2.2 src hsrc,if_pos rfl]
    rfl
  · intro v e hn he hs
    exact (hdone e he).elim
  · intro v hn hnone
    by_cases hv:vertex_valid g v
    · rw [dijkstra_array_state_dist_valid hv,hi.2.2.2.2 v hv,if_neg hn]
      simp only [cell_as_distance,DijkstraGraph.cell_as_distance,ite_true]
    · simp only [dijkstra_array_state,if_neg hv]
 theorem dijkstra_edge_math_state_empty {g:G} {src u:Int} {before after:Int→Prop} {values:List Int} {done:E→Prop}
    (hu:vertex_valid g u) (ha:visited_set_add before u after) (hi:dijkstra_math_invariant g src before values)
    (hmin:dijkstra_selected_min g before values u) (hdone:∀e,¬done e):
    dijkstra_edge_math_state g src before after u values done values:=by
  refine ⟨ha,hi,hmin,?_⟩
  unfold dijkstra_after_visit_state
  rw [dijkstra_array_state_visit hu ha]
  exact ⟨fun _=>Iff.rfl,rfl,(fun _ e _ hd _=>(hdone e hd).elim),fun _ _ _=>rfl⟩
theorem dijkstra_edge_math_state_no_done_target_dist_base {g:G} {src u v:Int} {before after:Int→Prop}
    {base values:List Int} {done:E→Prop} {edge:E}
    (hnot:¬done edge) (hne:v≠u) (hs:step_aux g edge u v)
    (h:dijkstra_edge_math_state g src before after u base done values):
    (dijkstra_array_state g after values).dist v=(dijkstra_after_visit_state g before base u).dist v:=
  h.2.2.2.2.2.2 v hne (fun e hd he=>dijkstra_done_no_same_target hnot hs hd he)
 theorem dijkstra_edge_math_state_relax_update {g:G} {src u v d w c:Int} {before after:Int→Prop}
    {base values:List Int} {done:E→Prop} {edge:E}
    (hg:graph_wf g) (hshape:vector_shape values) (hv:storage_index v)
    (hd:dist_cell base u=d) (hdf:d<infinity) (hc:c<infinity) (hcdef:c=d+w)
    (hw:weight g edge=some w) (hbetter:c<dist_cell values v)
    (hsubset:∀e,done e→∃v,step_aux g e u v) (hnot:¬done edge) (hs:step_aux g edge u v)
    (h:dijkstra_edge_math_state g src before after u base done values):
    dijkstra_edge_math_state g src before after u base (fun e=>done e ∨ e=edge) (replace_Znth v c values):=by
  have hne:v≠u:=by
    intro he;subst v;exact GraphLib.no_self_loop g edge u hg hs
  have hbase:=dijkstra_edge_math_state_no_done_target_dist_base hnot hne hs h
  rcases h with ⟨ha,hi,hm,hinv⟩
  refine ⟨ha,hi,hm,dijkstra_relax_step_invariant_add_edge hsubset hnot hs hne hinv (fun _=>Iff.rfl)
    (dijkstra_array_state_dist_replace_other hv (Ne.symm hne)) ?_
    (fun x hx=>dijkstra_array_state_dist_replace_other hv hx)⟩
  rw [dijkstra_array_state_dist_replace_same hshape hs.2.2.1 hv hc,←hbase]
  change some c=Z_op_min ((dijkstra_array_state g after values).dist v)
    (Z_op_plus ((dijkstra_array_state g before base).dist u) (weight g edge))
  rw [dijkstra_array_state_dist_valid hs.2.2.1,dijkstra_array_state_dist_valid hs.2.1,hd,hw]
  have hsome:cell_as_distance d=some d:=by
    simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by omega : d≠infinity)]
  rw [hsome]
  change some c=Z_op_min (cell_as_distance (dist_cell values v)) (some (d+w))
  rw [←hcdef,cell_min_finite_update hbetter]
 theorem dijkstra_edge_math_state_relax_skip {g:G} {src u v d w c:Int} {before after:Int→Prop}
    {base values:List Int} {done:E→Prop} {edge:E}
    (hg:graph_wf g) (hd:dist_cell base u=d) (hdf:d<infinity) (hc:c<infinity) (hcdef:c=d+w)
    (hw:weight g edge=some w) (hskip:dist_cell values v≤c)
    (hsubset:∀e,done e→∃v,step_aux g e u v) (hnot:¬done edge) (hs:step_aux g edge u v)
    (h:dijkstra_edge_math_state g src before after u base done values):
    dijkstra_edge_math_state g src before after u base (fun e=>done e ∨ e=edge) values:=by
  have hne:v≠u:=by
    intro he;subst v;exact GraphLib.no_self_loop g edge u hg hs
  have hbase:=dijkstra_edge_math_state_no_done_target_dist_base hnot hne hs h
  rcases h with ⟨ha,hi,hm,hinv⟩
  refine ⟨ha,hi,hm,dijkstra_relax_step_invariant_add_edge hsubset hnot hs hne hinv (fun _=>Iff.rfl) rfl ?_ (fun _ _=>rfl)⟩
  rw [←hbase]
  change (dijkstra_array_state g after values).dist v=Z_op_min ((dijkstra_array_state g after values).dist v)
    (Z_op_plus ((dijkstra_array_state g before base).dist u) (weight g edge))
  rw [dijkstra_array_state_dist_valid hs.2.2.1,dijkstra_array_state_dist_valid hs.2.1,hd,hw]
  have hsome:cell_as_distance d=some d:=by
    simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by omega : d≠infinity)]
  rw [hsome]
  change cell_as_distance (dist_cell values v)=Z_op_min (cell_as_distance (dist_cell values v)) (some (d+w))
  rw [←hcdef,cell_min_finite_skip hskip hc]
theorem dijkstra_first_step_math_state_done_equiv {g:G} {src:Int} {a b:E→Prop} {values:List Int}
    (he:∀e,a e↔b e) (h:dijkstra_first_step_math_state g src a values):dijkstra_first_step_math_state g src b values:=by
  have heq:a=b:=funext (fun e=>propext (he e))
  rwa [←heq]
 theorem dijkstra_edge_math_state_done_equiv {g:G} {src u:Int} {before after:Int→Prop} {base values:List Int} {a b:E→Prop}
    (he:∀e,a e↔b e) (h:dijkstra_edge_math_state g src before after u base a values):
    dijkstra_edge_math_state g src before after u base b values:=by
  have heq:a=b:=funext (fun e=>propext (he e))
  rwa [←heq]
theorem dijkstra_edge_math_state_full_done_to_math {g:G} {src u:Int} {before after:Int→Prop} {base values:List Int} {done:E→Prop}
    (hg:graph_wf g) (hn:nonnegative_edges g) (he:∀e,done e↔∃v,step_aux g e u v)
    (h:dijkstra_edge_math_state g src before after u base done values):dijkstra_math_invariant g src after values:=by
  have hh:=dijkstra_edge_math_state_done_equiv he h
  exact relax_full_done_to_math_state hg hn hh.2.1.1 hh.2.1.2.1 hh.2.1.2.2 hh.2.2.1 hh.2.2.2
theorem dijkstra_reachable_vertex_valid {g:G} {src v:Int} (hs:vertex_valid g src) (h:reachable g src v):vertex_valid g v:=by
  by_cases he:src=v
  · exact he ▸ hs
  · exact (reachable_vvalid src v he h).2
 theorem dijkstra_valid_epath_weight_some {g:G} {u v:Int} {es:List E}
    (h:valid_epath (P:=PathData) g u es v):∃w,epath_weight g es=some w:=by
  induction es generalizing u v with
  | nil=>exact ⟨0,rfl⟩
  | cons e es ih=>
    obtain ⟨mid,hs,hr⟩:=valid_epath_cons_inv g u e es v h
    obtain ⟨w,hw⟩:=hs.2.2.2
    obtain ⟨r,hrw⟩:=ih hr
    rw [epath_weight_cons,hrw,hs.1]
    change ∃x,Z_op_plus (g.edge_weight u mid) (some r)=some x
    rw [hw];exact ⟨w+r,rfl⟩
end DijkstraLinkedForwardStar
