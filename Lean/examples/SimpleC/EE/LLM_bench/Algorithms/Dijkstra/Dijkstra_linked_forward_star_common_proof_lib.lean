import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_common_lib
namespace DijkstraLinkedForwardStar
open AUXLib GraphLib DijkstraGraph MaxMinLib
set_option maxHeartbeats 800000
set_option linter.unusedVariables false
 theorem graph_has_size_bounds {g:G} {n:Int} (h:graph_has_size g n):0≤n ∧ n≤max_vertices:=h.2
 theorem graph_has_size_vertex_valid_bounds {g:G} {n v:Int} (h:graph_has_size g n) (hv:vertex_valid g v):
    (0<n ∧ n≤max_vertices) ∧ 0≤v ∧ v<n:=by
  unfold vertex_valid DijkstraGraph.vertex_valid at hv
  rw [h.1] at hv
  exact ⟨⟨by omega,h.2.2⟩,hv⟩
 theorem graph_has_size_vertex_valid_storage {g:G} {n v:Int} (h:graph_has_size g n) (hv:vertex_valid g v):storage_index v:=by
  have hh:=graph_has_size_vertex_valid_bounds h hv
  unfold storage_index
  omega
 theorem dist_init_loop_start {values:List Int} (hs:vector_shape values):dist_init_loop 0 values:=by
  refine ⟨hs,⟨by omega,by decide⟩,?_⟩
  intro v hv hlt
  exact (not_lt_of_ge hv.1 hlt).elim
 theorem dist_init_loop_step {i:Int} {values:List Int} (hi:i<max_vertices) (h:dist_init_loop i values):
    dist_init_loop (i+1) (replace_Znth i infinity values):=by
  rcases h with ⟨hs,hr,ha⟩
  have hib:0≤i ∧ i<Zlength values:=⟨hr.1,by change Zlength values=max_vertices at hs;omega⟩
  refine ⟨?_,⟨by omega,by omega⟩,?_⟩
  · unfold vector_shape;rw [Zlength_replace_Znth];exact hs
  · intro v hv hlt
    have hvb:0≤v ∧ v<Zlength values:=by change Zlength values=max_vertices at hs;exact ⟨hv.1,by have hh:=hv.2;omega⟩
    unfold dist_cell
    by_cases he:v=i
    · subst v;exact Znth_replace_Znth_Same infinity values i infinity hib
    · rw [Znth_replace_Znth_Diff infinity values i v infinity hib hvb (Ne.symm he)]
      exact ha v hv (by omega)
 theorem dist_init_loop_replace_source_cell {src v:Int} {values:List Int}
    (hs:storage_index src) (hv:storage_index v) (h:dist_init_loop max_vertices values):
    dist_cell (replace_Znth src 0 values) v=if v=src then 0 else infinity:=by
  have hsrc:0≤src ∧ src<Zlength values:=⟨hs.1,by have hh:=h.1;change Zlength values=max_vertices at hh;have hb:=hs.2;omega⟩
  have hvb:0≤v ∧ v<Zlength values:=⟨hv.1,by have hh:=h.1;change Zlength values=max_vertices at hh;have hb:=hv.2;omega⟩
  unfold dist_cell
  by_cases he:v=src
  · subst v;rw [if_pos rfl,Znth_replace_Znth_Same infinity values src 0 hsrc]
  · rw [if_neg he,Znth_replace_Znth_Diff infinity values src v 0 hsrc hvb (Ne.symm he)]
    exact h.2.2 v hv hv.2
 theorem dist_init_loop_to_dijkstra_init_dist {n src:Int} {values:List Int}
    (hn:0<n ∧ n≤max_vertices) (hs:0≤src ∧ src<n) (h:dist_init_loop max_vertices values):
    dijkstra_init_dist n src (replace_Znth src 0 values):=by
  have hsrc:storage_index src:=⟨hs.1,by omega⟩
  refine ⟨?_,?_,hn,hs,?_⟩
  · unfold vector_shape;rw [Zlength_replace_Znth];exact h.1
  · intro v hv
    rw [dist_init_loop_replace_source_cell hsrc hv h]
    split <;> norm_num [DijkstraGraph.infinity]
  · intro v hv
    exact dist_init_loop_replace_source_cell hsrc ⟨hv.1,by omega⟩ h
 theorem initial_dist_values_shape (src:Int):vector_shape (initial_dist_values src):=by
  unfold vector_shape initial_dist_values
  rw [Zlength_replace_Znth,Zlength_correct,List.length_replicate]
  decide
 theorem initial_dist_values_cell {src v:Int} (hs:storage_index src) (hv:storage_index v):
    dist_cell (initial_dist_values src) v=if v=src then 0 else infinity:=by
  have hlen:Zlength (List.replicate max_vertices.toNat infinity)=max_vertices:=by decide
  have hsrc:0≤src ∧ src<Zlength (List.replicate max_vertices.toNat infinity):=by rw [hlen];exact hs
  have hvb:0≤v ∧ v<Zlength (List.replicate max_vertices.toNat infinity):=by rw [hlen];exact hv
  unfold dist_cell initial_dist_values
  by_cases he:v=src
  · subst v;rw [if_pos rfl,Znth_replace_Znth_Same infinity _ src 0 hsrc]
  · rw [if_neg he,Znth_replace_Znth_Diff infinity _ src v 0 hsrc hvb (Ne.symm he)]
    change Znth v (repeat_Z infinity max_vertices) infinity=infinity
    exact Znth_repeat_lt infinity max_vertices.toNat v infinity (by simpa only [max_vertices] using hv)
 theorem initial_dist_values_safe {src:Int} (hs:storage_index src):dist_values_safe (initial_dist_values src):=by
  intro v hv
  rw [initial_dist_values_cell hs hv]
  split <;> norm_num [DijkstraGraph.infinity]
 theorem initial_dist_values_init {n src:Int} (hn:0<n ∧ n≤max_vertices) (hs:0≤src ∧ src<n):
    dijkstra_init_dist n src (initial_dist_values src):=by
  have hsrc:storage_index src:=⟨hs.1,by omega⟩
  exact ⟨initial_dist_values_shape src,initial_dist_values_safe hsrc,hn,hs,fun v hv=>initial_dist_values_cell hsrc ⟨hv.1,by omega⟩⟩
 theorem distance_as_cell_cell_as_distance (x:Int):distance_as_cell (cell_as_distance x)=x:=by
  by_cases he:x=infinity
  · subst x
    simp only [distance_as_cell,cell_as_distance,DijkstraGraph.distance_as_cell,DijkstraGraph.cell_as_distance,ite_true]
  · simp only [distance_as_cell,cell_as_distance,DijkstraGraph.distance_as_cell,DijkstraGraph.cell_as_distance,if_neg he]

 theorem cell_as_distance_distance_as_cell (x:Option Int) (h:x≠some infinity):cell_as_distance (distance_as_cell x)=x:=by
  cases x with
  | none=>simp only [distance_as_cell,cell_as_distance,DijkstraGraph.distance_as_cell,DijkstraGraph.cell_as_distance,ite_true]
  | some x=>
    have hn:x≠infinity:=fun he=>h (congrArg some he)
    simp only [distance_as_cell,cell_as_distance,DijkstraGraph.distance_as_cell,DijkstraGraph.cell_as_distance,if_neg hn]
 theorem dijkstra_array_state_dist_valid {g:G} {vs:Int→Prop} {values:List Int} {v:Int} (hv:vertex_valid g v):
    (dijkstra_array_state g vs values).dist v=cell_as_distance (dist_cell values v):=by
  simp only [dijkstra_array_state,if_pos hv]
 theorem dijkstra_array_state_model {g:G} {vs:Int→Prop} {values:List Int}
    (hs:vector_shape values) (hsafe:dist_values_safe values):graph_state_model g vs values (dijkstra_array_state g vs values):=by
  refine ⟨⟨hs,hsafe,?_⟩,?_,?_⟩
  · intro v hv
    rw [dijkstra_array_state_dist_valid hv,distance_as_cell_cell_as_distance]
  · intro v hv
    change vs v↔vertex_valid g v ∧ vs v
    exact ⟨fun hh=>⟨hv,hh⟩,And.right⟩
  · intro v hv
    simp only [dijkstra_array_state,if_neg hv,not_false_eq_true,hv,false_and,true_and,ite_false,and_true]
 theorem graph_state_model_state_distance_cell {g:G} {vs:Int→Prop} {values:List Int} {s:state} {v:Int}
    (h:graph_state_model g vs values s) (hv:vertex_valid g v):state_distance_cell v s=dist_cell values v:=(h.1.2.2 v hv).symm
 theorem next_chain_bounds {nv:List Int} {e i:Int} (h:next_chain nv e i):0≤e ∧ e<Zlength nv:=by
  cases h with
  | here _ hb=>exact hb
  | next _ _ hb _ _=>exact hb
 theorem next_chain_target_bounds {nv:List Int} {e i:Int} (h:next_chain nv e i):0≤i ∧ i<Zlength nv:=by
  induction h with
  | here _ hb=>exact hb
  | next _ _ _ _ _ ih=>exact ih
 theorem next_chain_minus_one_false {nv:List Int} {i:Int}:¬next_chain nv (-1) i:=by
  intro h
  have hb:=next_chain_bounds h
  omega
 theorem next_chain_trans {nv:List Int} {i j k:Int} (h:next_chain nv i j) (h2:next_chain nv j k):next_chain nv i k:=by
  induction h with
  | here _ _=>exact h2
  | next a _ hb hn _ ih=>exact .next a k hb hn (ih h2)
theorem dist_cell_replace_Znth_same {values:List Int} {i x:Int}
    (hs:vector_shape values) (hi:storage_index i):dist_cell (replace_Znth i x values) i=x:=by
  apply Znth_replace_Znth_Same
  rw [hs];exact hi
 theorem dist_cell_replace_Znth_diff {values:List Int} {i j x:Int}
    (hs:vector_shape values) (hi:storage_index i) (hj:storage_index j) (hne:j≠i):
    dist_cell (replace_Znth i x values) j=dist_cell values j:=by
  apply Znth_replace_Znth_Diff
  · rw [hs];exact hi
  · rw [hs];exact hj
  · exact Ne.symm hne
 theorem dist_values_safe_replace_Znth {values:List Int} {i x:Int}
    (hs:vector_shape values) (h:dist_values_safe values) (hi:storage_index i) (hx:0≤x ∧ x≤infinity):
    dist_values_safe (replace_Znth i x values):=by
  intro j hj
  by_cases he:j=i
  · subst j;rw [dist_cell_replace_Znth_same hs hi];exact hx
  · rw [dist_cell_replace_Znth_diff hs hi hj he];exact h j hj
 theorem dist_cell_Znth_0 {values:List Int} {i:Int} (hs:vector_shape values) (hi:storage_index i):dist_cell values i=Znth i values 0:=by
  apply Znth_indep
  rw [hs];exact hi
 theorem dijkstra_init_dist_graph_state_model_initial {g:G} {n src:Int} {vs:Int→Prop} {values:List Int}
    (hg:graph_has_size g n) (hsrc:vertex_valid g src) (he:visited_set_empty vs)
    (hi:dijkstra_init_dist n src values):graph_state_model g vs values (initial_state src):=by
  refine ⟨⟨hi.1,hi.2.1,?_⟩,?_,?_⟩
  · intro v hv
    have hb:=(graph_has_size_vertex_valid_bounds hg hv).2
    rw [hi.2.2.2.2 v hb]
    change (if v=src then 0 else infinity)=distance_as_cell (if v=src then some 0 else none)
    split <;> rfl
  · intro v hv
    exact ⟨he v,False.elim⟩
  · intro v hv
    have hn:v≠src:=fun heq=>hv (heq ▸ hsrc)
    exact ⟨by simp only [initial_state,if_neg hn],id⟩
 theorem graph_state_model_visit_state {g:G} {vs after:Int→Prop} {values:List Int} {s:state} {u:Int}
    (h:graph_state_model g vs values s) (hu:vertex_valid g u) (ha:visited_set_add vs u after):
    graph_state_model g after values (set_state_visited u s):=by
  refine ⟨h.1,?_,?_⟩
  · intro v hv
    change after v↔s.visited v ∨ v=u
    rw [ha v,h.2.1 v hv]
  · intro v hv
    have hh:=h.2.2 v hv
    exact ⟨hh.1,fun hr=>hr.elim hh.2 (fun he=>hv (he ▸ hu))⟩
private theorem Znth_replace_diff (l : List Int) (i j x d : Int)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hne : i ≠ j) : Znth j (replace_Znth i x l) d = Znth j l d := by
  have aux (l : List Int) (a b : Nat) (hne : a ≠ b) :
      (replace_nth a l x).getD b d = l.getD b d := by
    induction l generalizing a b with
    | nil => cases a <;> rfl
    | cons y ys ih =>
      cases a with
      | zero => cases b with
        | zero => exact (hne rfl).elim
        | succ b => rfl
      | succ a => cases b with
        | zero => rfl
        | succ b => exact ih a b (by omega)
  exact aux l i.toNat j.toNat (by omega)

 theorem graph_state_model_replace_Znth_set_state_distance {g:G} {vs:Int→Prop} {values:List Int} {s:state} {v c:Int}
    (h:graph_state_model g vs values s) (hv:vertex_valid g v) (hvs:storage_index v) (hc:0≤c ∧ c≤infinity):
    graph_state_model g vs (replace_Znth v c values) (set_state_distance v c s):=by
  refine ⟨⟨?_,dist_values_safe_replace_Znth h.1.1 h.1.2.1 hvs hc,?_⟩,h.2.1,?_⟩
  · unfold vector_shape;rw [Zlength_replace_Znth];exact h.1.1
  · intro w hw
    by_cases he:w=v
    · subst w
      rw [dist_cell_replace_Znth_same h.1.1 hvs]
      change c=distance_as_cell (if v=v then cell_as_distance c else s.dist v)
      rw [if_pos rfl,distance_as_cell_cell_as_distance]
    · change dist_cell (replace_Znth v c values) w=distance_as_cell (if w=v then cell_as_distance c else s.dist w)
      rw [if_neg he]
      unfold dist_cell
      rw [Znth_replace_diff values v w c infinity hvs.1 hw.1 (Ne.symm he)]
      exact h.1.2.2 w hw
  · intro w hw
    have hn:w≠v:=fun he=>hw (he ▸ hv)
    exact ⟨by simpa only [set_state_distance,if_neg hn] using (h.2.2 w hw).1,(h.2.2 w hw).2⟩
 theorem forward_star_model_head_case_0 {g:G} {n m:Int} {hv tv wv nv:List Int} {u:Int}
    (hg:graph_has_size g n) (h:forward_star_model g m hv tv wv nv) (hu:0≤u ∧ u<n):
    Znth u hv 0= -1 ∨ edge_index m (Znth u hv 0):=by
  have hb:0≤u ∧ u<g.vertex_count:=by rw [hg.1];exact hu
  have hl:=h.2.2.2.1.1
  have he:Znth u hv (-1)=Znth u hv 0:=Znth_indep _ _ _ _ (by rw [hl];exact hb)
  rw [←he]
  exact h.2.2.2.1.2 u hb
 theorem forward_star_model_edge_bounds {g:G} {m:Int} {hv tv wv nv:List Int} {e:Int}
    (h:forward_star_model g m hv tv wv nv) (he:edge_index m e):
    (0≤Znth e tv 0 ∧ Znth e tv 0<g.vertex_count) ∧ storage_index (Znth e tv 0) ∧
    (0≤Znth e wv 0 ∧ Znth e wv 0≤infinity):=by
  have hh:=h.2.2.2.2.1.2.2.2 e he
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩
 theorem forward_star_model_next_case_0 {g:G} {m:Int} {hv tv wv nv:List Int} {e:Int}
    (h:forward_star_model g m hv tv wv nv) (he:edge_index m e):
    Znth e nv 0= -1 ∨ edge_index m (Znth e nv 0):=by
  have hs:=h.2.2.2.2.1
  have hh:=hs.2.2.2 e he
  have heq:Znth e nv (-1)=Znth e nv 0:=Znth_indep _ _ _ _ (by rw [hs.2.2.1];exact he)
  rw [←heq];exact hh.2.2.2
theorem forward_star_current_edge_in_suffix {tv wv nv:List Int} {u e:Int}
    (hn:0≤e ∧ e<Zlength nv) (ht:0≤e ∧ e<Zlength tv):
    forward_star_suffix_edge_set tv wv nv u e (u,Znth e tv 0):=
  ⟨e,Znth e tv 0,Znth e wv 0,⟨by omega,.here e hn⟩,rfl,ht,rfl,rfl⟩
 theorem forward_star_suffix_edge_set_minus_one_false {tv wv nv:List Int} {u:Int} {e:E}:
    ¬forward_star_suffix_edge_set tv wv nv u (-1) e:=by
  rintro ⟨idx,v,w,h,_,_,_,_⟩
  exact h.1 rfl
 theorem forward_star_suffix_edge_set_tail_to_head {tv wv nv:List Int} {u edge:Int} {e:E}
    (hb:0≤edge ∧ edge<Zlength nv)
    (h:forward_star_suffix_edge_set tv wv nv u (Znth edge nv (-1)) e):
    forward_star_suffix_edge_set tv wv nv u edge e:=by
  obtain ⟨i,v,w,⟨hn,hc⟩,he,hi,ht,hw⟩:=h
  exact ⟨i,v,w,⟨by omega,.next edge i hb hn hc⟩,he,hi,ht,hw⟩
 theorem forward_star_done_edge_set_step_0 {hv tv wv nv:List Int} {u edge:Int} {e:E}
    (hw:forward_star_chain_wf hv tv nv) (hu:storage_index u)
    (hc:next_chain nv (Znth u hv (-1)) edge)
    (hn:0≤edge ∧ edge<Zlength nv) (ht:0≤edge ∧ edge<Zlength tv):
    forward_star_done_edge_set hv tv wv nv u (Znth edge nv 0) e↔
    forward_star_done_edge_set hv tv wv nv u edge e ∨ e=(u,Znth edge tv 0):=by
  classical
  have heq:Znth edge nv 0=Znth edge nv (-1):=Znth_indep _ _ _ _ hn
  rw [heq]
  have hout:forward_star_outgoing_edge_set hv tv wv nv u (u,Znth edge tv 0):=
    ⟨Znth edge tv 0,Znth edge wv 0,rfl,hu,edge,hc,ht,rfl,rfl⟩
  have hnot:¬forward_star_suffix_edge_set tv wv nv u (Znth edge nv (-1)) (u,Znth edge tv 0):=by
    rintro ⟨idx,v,w,⟨hne,htail⟩,he,hi,hv,hh⟩
    have he':Znth edge tv 0=v:=congrArg Prod.snd he
    have hchain:=next_chain_trans hc (.next edge idx hn hne htail)
    have hid:edge=idx:=hw.2.1 u edge idx hu hc hchain ht hi (he'.trans hv.symm)
    subst idx
    exact hw.1 edge hn hne htail
  constructor
  · rintro ⟨ho,hnt⟩
    by_cases hh:forward_star_suffix_edge_set tv wv nv u edge e
    · obtain ⟨idx,v,w,⟨hne,hchain⟩,he,hi,hv,hh⟩:=hh
      cases hchain with
      | here _ hb=>exact Or.inr (he.trans (congrArg (fun v=>(u,v)) hv.symm))
      | next a b hb hne hc=>exact (hnt ⟨_,v,w,⟨hne,hc⟩,he,hi,hv,hh⟩).elim
    · exact Or.inl ⟨ho,hh⟩
  · rintro (⟨ho,hn⟩|rfl)
    · exact ⟨ho,fun hh=>hn (forward_star_suffix_edge_set_tail_to_head ‹0≤edge ∧ edge<Zlength nv› hh)⟩
    · exact ⟨hout,hnot⟩
 theorem forward_star_edge_step_aux_and_weight {g:G} {m:Int} {hv tv wv nv:List Int} {u v w:Int}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u)
    (he:forward_star_edge hv tv wv nv u v w):step_aux g (u,v) u v ∧ weight g (u,v)=some w:=by
  have hed:=h.2.2.2.2.1
  obtain ⟨hus,idx,hc,ht,hv',hw⟩:=he
  have hi:edge_index m idx:=by rw [hed.1] at ht;exact ht
  have hb:=hed.2.2.2 idx hi
  have hvg:vertex_valid g v:=by rw [←hv'];exact hb.1
  have hweight: g.edge_weight u v=some w:=
    (h.2.2.2.2.2.1 u v w hu hvg).mpr ⟨hus,idx,hc,ht,hv',hw⟩
  exact ⟨⟨rfl,hu,hvg,w,hweight⟩,hweight⟩
 theorem forward_star_outgoing_edge_set_equiv_step_aux {g:G} {m:Int} {hv tv wv nv:List Int} {u:Int} {e:E}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u):
    forward_star_outgoing_edge_set hv tv wv nv u e↔∃v,step_aux g e u v:=by
  constructor
  · rintro ⟨v,w,rfl,he⟩
    exact ⟨v,(forward_star_edge_step_aux_and_weight h hu he).1⟩
  · rintro ⟨v,he⟩
    obtain ⟨w,hw⟩:=he.2.2.2
    exact ⟨v,w,he.1,(h.2.2.2.2.2.1 u v w hu he.2.2.1).mp hw⟩
 theorem forward_star_done_edge_set_minus_one_equiv_step_aux {g:G} {m:Int} {hv tv wv nv:List Int} {u:Int} {e:E}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u):
    forward_star_done_edge_set hv tv wv nv u (-1) e↔∃v,step_aux g e u v:=by
  constructor
  · intro hh;exact (forward_star_outgoing_edge_set_equiv_step_aux h hu).mp hh.1
  · intro hh;exact ⟨(forward_star_outgoing_edge_set_equiv_step_aux h hu).mpr hh,forward_star_suffix_edge_set_minus_one_false⟩
 theorem forward_star_done_edge_set_head_empty {g:G} {m:Int} {hv tv wv nv:List Int} {u:Int} {e:E}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u):
    ¬forward_star_done_edge_set hv tv wv nv u (Znth u hv 0) e:=by
  rintro ⟨⟨v,w,he,hus,idx,hc,ht,hv',hw⟩,hn⟩
  have heq:Znth u hv 0=Znth u hv (-1):=Znth_indep _ _ _ _ (by rw [h.2.2.2.1.1];exact hu)
  apply hn
  refine ⟨idx,v,w,⟨?_,?_⟩,he,ht,hv',hw⟩
  · rw [heq]
    intro hh;rw [hh] at hc;exact next_chain_minus_one_false hc
  · rwa [heq]
theorem forward_star_head_0_nil_or_chain {g:G} {m:Int} {hv tv wv nv:List Int} {u:Int}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u):
    Znth u hv 0= -1 ∨ next_chain nv (Znth u hv (-1)) (Znth u hv 0):=by
  have heq:Znth u hv 0=Znth u hv (-1):=Znth_indep _ _ _ _ (by rw [h.2.2.2.1.1];exact hu)
  rw [heq]
  rcases h.2.2.2.1.2 u hu with hh|hh
  · exact Or.inl hh
  · exact Or.inr (.here _ (by rw [h.2.2.2.2.1.2.2.1];exact hh))
 theorem forward_star_head_0_lower_bound {g:G} {m:Int} {hv tv wv nv:List Int} {u:Int}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u):-1≤Znth u hv 0:=by
  rcases forward_star_head_0_nil_or_chain h hu with hh|hh
  · omega
  · have hb:=next_chain_target_bounds hh;omega
theorem dijkstra_array_state_dist_replace_same {g:G} {vs:Int→Prop} {values:List Int} {v c:Int}
    (hs:vector_shape values) (hv:vertex_valid g v) (hvs:storage_index v) (hc:c<infinity):
    (dijkstra_array_state g vs (replace_Znth v c values)).dist v=some c:=by
  rw [dijkstra_array_state_dist_valid hv,dist_cell_replace_Znth_same hs hvs]
  simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by omega : c≠infinity)]
 theorem dijkstra_array_state_dist_replace_other {g:G} {vs:Int→Prop} {values:List Int} {v w c:Int}
    (hv:storage_index v) (hne:w≠v):
    (dijkstra_array_state g vs (replace_Znth v c values)).dist w=(dijkstra_array_state g vs values).dist w:=by
  by_cases hw:vertex_valid g w
  · rw [dijkstra_array_state_dist_valid hw,dijkstra_array_state_dist_valid hw]
    unfold dist_cell
    rw [Znth_replace_diff values v w c infinity hv.1 hw.1 (Ne.symm hne)]
  · simp only [dijkstra_array_state,if_neg hw]
 theorem cell_min_finite_update {x c:Int} (hc:c<x):Z_op_min (cell_as_distance x) (some c)=some c:=by
  apply Z_op_le_min_r
  by_cases hx:x=infinity
  · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,hx,ite_true]
    exact Z_op_le_none_r _
  · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg hx]
    change c≤x;omega
 theorem cell_min_finite_skip {x c:Int} (hx:x≤c) (hc:c<infinity):Z_op_min (cell_as_distance x) (some c)=cell_as_distance x:=by
  apply Z_op_le_min_l
  have hn:x≠infinity:=by omega
  simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg hn]
  exact hx
structure CurrentEdgeFacts (g:G) (hv tv wv nv:List Int) (u e:Int):Prop where
  u_storage:storage_index u
  target_valid:vertex_valid g (Znth e tv 0)
  target_storage:storage_index (Znth e tv 0)
  to_bounds:0≤e ∧ e<Zlength tv
  next_bounds:0≤e ∧ e<Zlength nv
  step:step_aux g (u,Znth e tv 0) u (Znth e tv 0)
  weight:GraphLib.weight g (u,Znth e tv 0)=some (Znth e wv 0)
  not_done:¬forward_star_done_edge_set hv tv wv nv u e (u,Znth e tv 0)
  done_update:∀a,forward_star_done_edge_set hv tv wv nv u (Znth e nv 0) a↔
    forward_star_done_edge_set hv tv wv nv u e a ∨ a=(u,Znth e tv 0)
  next_chain:Znth e nv 0= -1 ∨ DijkstraLinkedForwardStar.next_chain nv (Znth u hv (-1)) (Znth e nv 0)
 theorem current_edge_facts {g:G} {m:Int} {hv tv wv nv:List Int} {u e:Int}
    (h:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u)
    (hc:next_chain nv (Znth u hv (-1)) e) (he:edge_index m e):CurrentEdgeFacts g hv tv wv nv u e:=by
  have hed:=h.2.2.2.2.1
  have ht:0≤e ∧ e<Zlength tv:=by rw [hed.1];exact he
  have hnext:0≤e ∧ e<Zlength nv:=by rw [hed.2.2.1];exact he
  have hs:=hed.2.2.2 e he
  have hu_storage:storage_index u:=⟨hu.1,by have hb:=h.1.1.2;have hvb:=hu.2;omega⟩
  have hedge:forward_star_edge hv tv wv nv u (Znth e tv 0) (Znth e wv 0):=⟨hu_storage,e,hc,ht,rfl,rfl⟩
  have hstep:=forward_star_edge_step_aux_and_weight h hu hedge
  refine ⟨hu_storage,hs.1,hs.2.1,ht,hnext,hstep.1,hstep.2,?_,?_,?_⟩
  · intro hd
    exact hd.2 (forward_star_current_edge_in_suffix hnext ht)
  · intro a
    exact forward_star_done_edge_set_step_0 h.2.2.2.2.2.2.2 hu_storage hc hnext ht
  · rcases forward_star_model_next_case_0 h he with hn|hn
    · exact Or.inl hn
    · have hn0:0≤Znth e nv 0 ∧ Znth e nv 0<Zlength nv:=by rw [hed.2.2.1];exact hn
      have heq:Znth e nv (-1)=Znth e nv 0:=Znth_indep _ _ _ _ hnext
      apply Or.inr
      apply next_chain_trans hc
      apply next_chain.next e _ hnext
      · rw [heq];have hb:=hn.1;omega
      · rw [heq];exact .here _ hn0
theorem cell_as_distance_eq_none_iff (x:Int):cell_as_distance x=none↔x=infinity:=by
  by_cases hx:x=infinity
  · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,hx,ite_true]
  · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg hx,Option.noConfusion,hx,ite_false,reduceCtorEq]
 theorem cell_strict_not_le {x c:Int} (h:c<x):¬Z_op_le (cell_as_distance x) (some c):=by
  by_cases hx:x=infinity
  · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,hx,ite_true]
    exact id
  · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg hx]
    change ¬x≤c
    omega
end DijkstraLinkedForwardStar
