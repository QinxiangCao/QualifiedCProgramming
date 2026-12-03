import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_lib
open AUXLib GraphLib GraphLib.undirected.tree
open SimpleC.SL.IntLib MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib
set_option maxHeartbeats 800000
set_option maxRecDepth 4000
export SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_lib (V E G edge_connects undirected_edge default_edge default_edge_list edge_src edge_dst edge_endpoints_valid graph_step graph_wf valid_edges PathData path_vertices path_edges path_valid_prop concat_path_data destruct_path_1n P St empty_graph_of initSt initStPred PrimEnv state_vertex_count prim_state_is prim_state_graph_matches return_is_mst growing_subgraph_state visited_matches_state selected_edges_range_state selected_edges_exact_state selected_edges_match_state is_cut_edge get_min_cut_edge add_to_mst Prim_body Prim2 Prim2_loop matrix_index_valid matrix_entry adjacency_matrix_shape adjacency_matrix_model prim_adjacency_matrix_graph_model graph_total_weight prim_result_weight prim_input_weight_bound prim_result_weight_in_int64_range lowcost_prefix_sum lowcost_vertex_sum lowcost_state_sum lowcost_sum_matches_state lowcost_values_in_range is_cut_edge_to_vertex is_min_cut_edge_to_vertex vertex_has_parent_edge lowcost_parent_match add_edge_graph remove_edge_graph candidate_vertex candidate_vertex_exists_in_range min_vertex_in_range selected_parent_edge_is_min_cut_edge selected_parent_pair selected_parent_add_to_mst scan_one_matrix_neighbor_update matrix_row_edge_for_vertex add_matrix_row_edge_for_vertex scan_matrix_row_update scan_matrix_row_prefix_update scan_matrix_row_full_update row_result parent_choice prim_invariant)
namespace GraphMatrixPtr
export SimpleC.EE.QCP_demos_LLM.GraphMatrixPtr (store_graph row_rep)
end GraphMatrixPtr

def vertex_parent_matches_edge_parent (g:G) (src:V) (vp:List Int) (ep:List E):Prop:=
  ∀v,v∈g.graph_vertices → (0≤v ∧ v<Zlength vp) ∧ (0≤v ∧ v<Zlength ep) ∧
    (v=src → Znth v vp (-1) = -1 ∧ Znth v ep default_edge=default_edge) ∧
    ((Znth v vp (-1) = -1 ∧ Znth v ep default_edge=default_edge) ∨
      (Znth v vp (-1) ≠ -1 ∧ Znth v vp (-1) ∈g.graph_vertices ∧ Znth v vp (-1) ≠ v ∧
        Znth v ep default_edge=undirected_edge (Znth v vp (-1)) v ∧
        graph_step g (Znth v ep default_edge) (Znth v vp (-1)) v))
def inf_matrix (rows cols inf:Int):List (List Int):=List.replicate rows.toNat (repeat_Z inf cols)
def set_matrix_entry (m:List (List Int)) (u v w:Int):List (List Int):=
  replace_Znth u (replace_Znth v w (Znth u m [])) m
def set_undirected_matrix_entry (m:List (List Int)) (u v w:Int):List (List Int):=
  set_matrix_entry (set_matrix_entry m u v w) v u w
def processed_parent_edge_cell (g:G) (vp:List Int) (ep:List E) (i u v w:Int):Prop:=
  ∃child parent e,child∈SumLib.Zrange 0 i ∧ child∈g.graph_vertices ∧ parent=Znth child vp (-1) ∧
    parent≠ -1 ∧ e=Znth child ep default_edge ∧ e=undirected_edge parent child ∧
    undirected_edge u v=e ∧ graph_step g e parent child ∧ g.graph_weight e=w
def result_matrix_parent_prefix (g:G) (src:V) (input result:List (List Int))
    (vp:List Int) (ep:List E) (inf i:Int):Prop:=
  adjacency_matrix_shape (Zlength input) result ∧ vertex_parent_matches_edge_parent g src vp ep ∧
  ∀u v,u∈g.graph_vertices → v∈g.graph_vertices →
    (∃w,processed_parent_edge_cell g vp ep i u v w ∧ matrix_entry result u v=w ∧ matrix_entry input u v=w) ∨
    ((∀w,¬processed_parent_edge_cell g vp ep i u v w) ∧ matrix_entry result u v=inf)
noncomputable def prim_result_matrix_matches (result:List (List Int)) (rg:G) (inf:Int):Prop:=
  adjacency_matrix_model (Zlength (bijective_listV rg)) result rg inf

theorem vertex_parent_matches_default_edge_parent (n:Int) (m:List (List Int)) (g:G) (inf src:Int)
    (hm:adjacency_matrix_model n m g inf):
    vertex_parent_matches_edge_parent g src (repeat_Z (-1) n) (default_edge_list n):=by
  intro v hv
  have hb:=adjacency_matrix_vertex_bounds n m g inf v hm hv
  have hn:0≤n:=by omega
  have hlen:Zlength (repeat_Z (-1:Int) n)=n:=by simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  have helen:Zlength (default_edge_list n)=n:=by simp only[default_edge_list,Zlength,List.length_replicate,Int.ofNat_eq_coe];omega
  refine ⟨by rw[hlen];exact hb,by rw[helen];exact hb,?_,?_⟩
  all_goals
    simp only[repeat_Z,default_edge_list]
    rw[Znth_repeat_lt (-1) n.toNat v (-1) (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hb),
      Znth_repeat_lt default_edge n.toNat v default_edge (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hb)]
  · exact fun _=>⟨rfl,rfl⟩
  · exact Or.inl ⟨rfl,rfl⟩

theorem vertex_parent_matches_edge_parent_update_matrix (n:Int) (m:List (List Int)) (g:G)
    (inf src:Int) (vp:List Int) (ep:List E) (u j:Int) (hm:adjacency_matrix_model n m g inf)
    (hp:vertex_parent_matches_edge_parent g src vp ep) (hu:0≤u ∧ u<n) (hj:0≤j ∧ j<n)
    (hne:u≠j) (hsrc:j≠src) (hedge:matrix_entry m u j≠inf):
    vertex_parent_matches_edge_parent g src (replace_Znth j u vp) (replace_Znth j (undirected_edge u j) ep):=by
  have hjg:=adjacency_matrix_vertex_in_graph n m g inf j hm hj
  have hjb:=hp j hjg
  intro v hv
  have hb:=hp v hv
  refine ⟨by rw[Zlength_replace_Znth];exact hb.1,by rw[Zlength_replace_Znth];exact hb.2.1,?_⟩
  by_cases he:j=v
  · subst v
    rw[Znth_replace_Znth_Same (-1) vp j u hjb.1,
      Znth_replace_Znth_Same default_edge ep j (undirected_edge u j) hjb.2.1]
    exact ⟨fun h=>False.elim (hsrc h),Or.inr ⟨by omega,adjacency_matrix_vertex_in_graph n m g inf u hm hu,hne,rfl,(hm.2.2.2.2.2 u j hu hj hedge).2.1⟩⟩
  · rw[Znth_replace_Znth_Diff (-1) vp j v u hjb.1 hb.1 he,
      Znth_replace_Znth_Diff default_edge ep j v (undirected_edge u j) hjb.2.1 hb.2.1 he]
    exact hb.2.2

theorem set_matrix_entry_shape (n:Int) (m:List (List Int)) (u v w:Int)
    (hm:adjacency_matrix_shape n m) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n):
    adjacency_matrix_shape n (set_matrix_entry m u v w):=by
  refine ⟨by rw[set_matrix_entry,Zlength_replace_Znth];exact hm.1,?_⟩
  intro r hr
  unfold set_matrix_entry
  by_cases he:u=r
  · subst r
    rw[Znth_replace_Znth_Same [] m u _ (by rw[hm.1];exact hu),Zlength_replace_Znth]
    exact hm.2 u hu
  · rw[Znth_replace_Znth_Diff [] m u r _ (by rw[hm.1];exact hu) (by rw[hm.1];exact hr) he]
    exact hm.2 r hr

theorem set_undirected_matrix_entry_shape (n:Int) (m:List (List Int)) (u v w:Int)
    (hm:adjacency_matrix_shape n m) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n):
    adjacency_matrix_shape n (set_undirected_matrix_entry m u v w):=
  set_matrix_entry_shape n _ v u w (set_matrix_entry_shape n m u v w hm hu hv) hv hu

theorem matrix_entry_set_matrix_entry_same (n:Int) (m:List (List Int)) (u v w:Int)
    (hm:adjacency_matrix_shape n m) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n):
    matrix_entry (set_matrix_entry m u v w) u v=w:=by
  unfold matrix_entry set_matrix_entry
  rw[Znth_replace_Znth_Same [] m u _ (by rw[hm.1];exact hu),
    Znth_replace_Znth_Same 0 _ v w (by rw[hm.2 u hu];exact hv)]

theorem matrix_entry_set_matrix_entry_diff (n:Int) (m:List (List Int)) (r c u v w:Int)
    (hm:adjacency_matrix_shape n m) (hr:0≤r ∧ r<n) (hc:0≤c ∧ c<n)
    (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n) (hne:r≠u ∨ c≠v):
    matrix_entry (set_matrix_entry m u v w) r c=matrix_entry m r c:=by
  unfold matrix_entry set_matrix_entry
  by_cases he:u=r
  · subst r
    rw[Znth_replace_Znth_Same [] m u _ (by rw[hm.1];exact hu)]
    exact Znth_replace_Znth_Diff 0 _ v c w (by rw[hm.2 u hu];exact hv) (by rw[hm.2 u hu];exact hc)
      (by rcases hne with hn|hn;exact False.elim (hn rfl);exact Ne.symm hn)
  · rw[Znth_replace_Znth_Diff [] m u r _ (by rw[hm.1];exact hu) (by rw[hm.1];exact hr) he]

theorem matrix_entry_set_undirected_matrix_entry_left (n:Int) (m:List (List Int)) (u v w:Int)
    (hm:adjacency_matrix_shape n m) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n):
    matrix_entry (set_undirected_matrix_entry m u v w) u v=w:=by
  unfold set_undirected_matrix_entry
  by_cases he:u=v
  · subst v
    exact matrix_entry_set_matrix_entry_same n _ u u w (set_matrix_entry_shape n m u u w hm hu hu) hu hu
  · rw[matrix_entry_set_matrix_entry_diff n _ u v v u w (set_matrix_entry_shape n m u v w hm hu hv) hu hv hv hu (Or.inl he)]
    exact matrix_entry_set_matrix_entry_same n m u v w hm hu hv

theorem matrix_entry_set_undirected_matrix_entry_right (n:Int) (m:List (List Int)) (u v w:Int)
    (hm:adjacency_matrix_shape n m) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n):
    matrix_entry (set_undirected_matrix_entry m u v w) v u=w:=
  matrix_entry_set_matrix_entry_same n _ v u w (set_matrix_entry_shape n m u v w hm hu hv) hv hu

theorem matrix_entry_set_undirected_matrix_entry (n:Int) (m:List (List Int)) (u v w r c:Int)
    (hm:adjacency_matrix_shape n m) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n)
    (hr:0≤r ∧ r<n) (hc:0≤c ∧ c<n):
    matrix_entry (set_undirected_matrix_entry m u v w) r c=
      if undirected_edge r c=undirected_edge u v then w else matrix_entry m r c:=by
  split_ifs with he
  · rcases undirected_edge_eq_cases r c u v he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact matrix_entry_set_undirected_matrix_entry_left n m _ _ w hm hu hv
    · exact matrix_entry_set_undirected_matrix_entry_right n m _ _ w hm hu hv
  · unfold set_undirected_matrix_entry
    have h1:r≠u ∨ c≠v:=by by_contra hn;push_neg at hn;exact he (by rw[hn.1,hn.2])
    have h2:r≠v ∨ c≠u:=by by_contra hn;push_neg at hn;exact he (by rw[hn.1,hn.2,undirected_edge_comm])
    rw[matrix_entry_set_matrix_entry_diff n _ r c v u w (set_matrix_entry_shape n m u v w hm hu hv) hr hc hv hu h2]
    exact matrix_entry_set_matrix_entry_diff n m r c u v w hm hr hc hu hv h1

theorem inf_matrix_shape (n inf:Int) (hn:0≤n):adjacency_matrix_shape n (inf_matrix n n inf):=by
  constructor
  · simp only[inf_matrix,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]
  · intro u hu
    unfold inf_matrix
    rw[Znth_repeat_lt [] n.toNat u (repeat_Z inf n) (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hu)]
    simp only[repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]

theorem matrix_entry_inf_matrix (n inf u v:Int) (hn:0≤n) (hu:0≤u ∧ u<n) (hv:0≤v ∧ v<n):
    matrix_entry (inf_matrix n n inf) u v=inf:=by
  unfold matrix_entry inf_matrix repeat_Z
  rw[Znth_repeat_lt [] n.toNat u (List.replicate n.toNat inf) (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hu),
    Znth_repeat_lt 0 n.toNat v inf (by simpa only[Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hv)]

theorem processed_parent_edge_cell_mono (g:G) (vp:List Int) (ep:List E) (i j u v w:Int)
    (hij:i≤j) (h:processed_parent_edge_cell g vp ep i u v w):processed_parent_edge_cell g vp ep j u v w:=by
  obtain ⟨c,p,e,hc,rest⟩:=h
  refine ⟨c,p,e,(SumLib.In_Zrange 0 j c).mp ?_,rest⟩
  have hb:=(SumLib.In_Zrange 0 i c).mpr hc
  omega

theorem processed_parent_edge_cell_weight (g:G) (vp:List Int) (ep:List E) (i u v w:Int)
    (h:processed_parent_edge_cell g vp ep i u v w):g.graph_weight (undirected_edge u v)=w:=by
  obtain ⟨_,_,e,_,_,_,_,_,_,he,_,hw⟩:=h
  exact he ▸ hw

theorem result_matrix_parent_prefix_zero_inf_matrix (n:Int) (input:List (List Int)) (g:G)
    (src:Int) (vp:List Int) (ep:List E) (inf:Int) (hn:0≤n)
    (hm:adjacency_matrix_model n input g inf) (hp:vertex_parent_matches_edge_parent g src vp ep):
    result_matrix_parent_prefix g src input (inf_matrix n n inf) vp ep inf 0:=by
  refine ⟨by rw[hm.1.1];exact inf_matrix_shape n inf hn,hp,?_⟩
  intro u v hu hv
  refine Or.inr ⟨?_,matrix_entry_inf_matrix n inf u v hn
    (adjacency_matrix_vertex_bounds n input g inf u hm hu) (adjacency_matrix_vertex_bounds n input g inf v hm hv)⟩
  rintro w ⟨c,p,e,hc,_⟩
  have hb:=(SumLib.In_Zrange 0 0 c).mpr hc
  omega

theorem result_matrix_parent_prefix_skip_invalid_parent (n:Int) (input result:List (List Int))
    (g:G) (src:Int) (vp:List Int) (ep:List E) (inf i:Int)
    (hm:adjacency_matrix_model n input g inf) (hp:result_matrix_parent_prefix g src input result vp ep inf i)
    (hi:0≤i ∧ i<n) (hbad:Znth i vp (-1)<0 ∨ n≤Znth i vp (-1)):
    result_matrix_parent_prefix g src input result vp ep inf (i+1):=by
  refine ⟨hp.1,hp.2.1,?_⟩
  intro u v hu hv
  rcases hp.2.2 u v hu hv with ⟨w,hcell,hr,hin⟩|⟨hno,hr⟩
  · exact Or.inl ⟨w,processed_parent_edge_cell_mono g vp ep i (i+1) u v w (by omega) hcell,hr,hin⟩
  · refine Or.inr ⟨?_,hr⟩
    rintro w ⟨c,p,e,hc,hcg,heq,hne,rest⟩
    have hcb:=(SumLib.In_Zrange 0 (i+1) c).mpr hc
    by_cases he:c=i
    · subst c
      rcases (hp.2.1 i hcg).2.2.2 with ⟨hnone,_⟩|⟨_,hpg,_⟩
      · exact hne (heq.trans hnone)
      · have hb:=adjacency_matrix_vertex_bounds n input g inf _ hm hpg
        omega
    · exact hno w ⟨c,p,e,(SumLib.In_Zrange 0 i c).mp (by omega),hcg,heq,hne,rest⟩

theorem result_matrix_parent_prefix_step (n:Int) (input result:List (List Int)) (g:G)
    (src:Int) (vp:List Int) (ep:List E) (inf i p w:Int)
    (hm:adjacency_matrix_model n input g inf) (hp:result_matrix_parent_prefix g src input result vp ep inf i)
    (hi:0≤i ∧ i<n) (hpi:0≤p ∧ p<n) (hpeq:p=Znth i vp (-1)) (hw:w=matrix_entry input p i):
    result_matrix_parent_prefix g src input (set_undirected_matrix_entry result p i w) vp ep inf (i+1):=by
  have hig:=adjacency_matrix_vertex_in_graph n input g inf i hm hi
  have hpg:=adjacency_matrix_vertex_in_graph n input g inf p hm hpi
  have hpar:=hp.2.1 i hig
  have hcanon:Znth i ep default_edge=undirected_edge p i ∧ graph_step g (undirected_edge p i) p i:=by
    rcases hpar.2.2.2 with ⟨hnone,_⟩|⟨_,_,_,he,hs⟩
    · rw[←hpeq] at hnone;omega
    · rw[←hpeq] at he hs
      exact ⟨he,he ▸ hs⟩
  have hweight:g.graph_weight (undirected_edge p i)=w:=(matrix_step_weight n input g inf _ p i hm hcanon.2).1.trans hw.symm
  have hshape:adjacency_matrix_shape n result:=by simpa only[hm.1.1] using hp.1
  refine ⟨by rw[hm.1.1];exact set_undirected_matrix_entry_shape n result p i w hshape hpi hi,hp.2.1,?_⟩
  intro u v hu hv
  have hub:=adjacency_matrix_vertex_bounds n input g inf u hm hu
  have hvb:=adjacency_matrix_vertex_bounds n input g inf v hm hv
  rw[matrix_entry_set_undirected_matrix_entry n result p i w u v hshape hpi hi hub hvb]
  split_ifs with he
  · refine Or.inl ⟨w,⟨i,p,undirected_edge p i,(SumLib.In_Zrange 0 (i+1) i).mp (by omega),hig,hpeq,by omega,hcanon.1.symm,rfl,he,hcanon.2,hweight⟩,rfl,?_⟩
    rcases undirected_edge_eq_cases u v p i he with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact hw.symm
    · exact (matrix_step_weight n input g inf _ _ _ hm (step_sym g _ _ _ hcanon.2)).1.symm.trans hweight
  · rcases hp.2.2 u v hu hv with ⟨w0,hcell,hr,hin⟩|⟨hno,hr⟩
    · exact Or.inl ⟨w0,processed_parent_edge_cell_mono g vp ep i (i+1) u v w0 (by omega) hcell,hr,hin⟩
    · refine Or.inr ⟨?_,hr⟩
      rintro w0 ⟨c,p0,e,hc,hcg,hp0,hpne,he0,hcanon0,huv,hstep,hweight0⟩
      have hcb:=(SumLib.In_Zrange 0 (i+1) c).mpr hc
      by_cases hci:c=i
      · subst c
        have heq:p0=p:=hp0.trans hpeq.symm
        exact he (huv.trans (hcanon0.trans (by rw[heq])))
      · exact hno w0 ⟨c,p0,e,(SumLib.In_Zrange 0 i c).mp (by omega),hcg,hp0,hpne,he0,hcanon0,huv,hstep,hweight0⟩

theorem adjacency_matrix_default_edge_not_in_graph (n:Int) (m:List (List Int)) (g:G) (inf:Int)
    (hm:adjacency_matrix_model n m g inf):default_edge∉g.graph_edges:=by
  intro he
  have hb:=(hm.2.2.2.2.1 default_edge he).1.1.1
  change (0:Int)≤ -1 at hb
  omega

theorem full_state_vertices_iff (n:Int) (m:List (List Int)) (g:G) (inf:Int) (s:St)
    (hm:adjacency_matrix_model n m g inf) (hg:growing_subgraph_state g s) (hc:state_vertex_count s=n):
    ∀v,v∈g.graph_vertices ↔ vvalid s.graph_in_state v:=by
  have hp:=full_state_vertex_perm n m g inf s hm hg hc
  intro v
  exact (hm.2.1 v).trans ((hp.mem_iff).symm.trans (bijective_vertices _ hg.1 v))

theorem processed_parent_edge_cell_full_iff (n:Int) (m:List (List Int)) (g:G) (src inf:Int)
    (s:St) (vp:List Int) (ep:List E) (u v w:Int)
    (hm:adjacency_matrix_model n m g inf) (hg:growing_subgraph_state g s) (hc:state_vertex_count s=n)
    (hsel:selected_edges_match_state g src s ep) (hp:vertex_parent_matches_edge_parent g src vp ep):
    processed_parent_edge_cell g vp ep n u v w ↔
      evalid s.graph_in_state (undirected_edge u v) ∧ g.graph_weight (undirected_edge u v)=w:=by
  have hall:=full_state_vertices_iff n m g inf s hm hg hc
  constructor
  · rintro ⟨c,p,e,hc0,hcg,hp0,hpne,he,hcanon,huv,hstep,hw⟩
    have hcs:c≠src:=by
      intro heq
      have hh:=(hp c hcg).2.2.1 heq
      exact hpne (hp0.trans hh.1)
    refine ⟨(hsel.2.2 _).mpr ⟨c,hcg,hcs,(hall c).mp hcg,huv.trans he⟩,huv ▸ hw⟩
  · rintro ⟨he,hw⟩
    obtain ⟨c,hcg,hcs,hcv,heq⟩:=(hsel.2.2 _).mp he
    have heold:=hsel.2.1 c hcg hcs hcv
    rcases (hp c hcg).2.2.2 with ⟨hnone,hedefault⟩|⟨hpne,hpg,hpne2,hcanon,hstep⟩
    · exact False.elim (adjacency_matrix_default_edge_not_in_graph n m g inf hm (hedefault ▸ heold))
    · exact ⟨c,Znth c vp (-1),Znth c ep default_edge,(hm.2.1 c).mp hcg,hcg,rfl,hpne,rfl,hcanon,heq,hstep,heq ▸ hw⟩

theorem prim_result_matrix_matches_from_parent_prefix (n:Int) (input result:List (List Int))
    (g rg:G) (inf src:Int) (s:St) (vp:List Int) (ep:List E)
    (hm:adjacency_matrix_model n input g inf) (hg:growing_subgraph_state g s)
    (hc:state_vertex_count s=n) (hrg:prim_state_graph_matches rg s)
    (hsel:selected_edges_match_state g src s ep) (hp:vertex_parent_matches_edge_parent g src vp ep)
    (hr:result_matrix_parent_prefix g src input result vp ep inf n):prim_result_matrix_matches result rg inf:=by
  classical
  change s.graph_in_state=rg at hrg
  subst rg
  change adjacency_matrix_model (state_vertex_count s) result s.graph_in_state inf
  rw[hc]
  have hall:=full_state_vertices_iff n input g inf s hm hg hc
  have hcells:=processed_parent_edge_cell_full_iff n input g src inf s vp ep
  have hlookup (u v:Int) (hu:u∈g.graph_vertices) (hv:v∈g.graph_vertices):
      matrix_entry result u v=if evalid s.graph_in_state (undirected_edge u v) then g.graph_weight (undirected_edge u v) else inf:=by
    rcases hr.2.2 u v hu hv with ⟨w,hw,hres,hin⟩|⟨hno,hres⟩
    · have he:=(hcells u v w hm hg hc hsel hp).mp hw
      rw[if_pos he.1,hres,he.2]
    · have he:¬evalid s.graph_in_state (undirected_edge u v):=by
        intro he
        exact hno _ ((hcells u v _ hm hg hc hsel hp).mpr ⟨he,rfl⟩)
      rw[if_neg he];exact hres
  have hcanon (e:E) (he:evalid s.graph_in_state e):undirected_edge e.1 e.2=e:=by
    obtain ⟨c,hcg,hcs,hcv,heq⟩:=(hsel.2.2 e).mp he
    have heold:=hsel.2.1 c hcg hcs hcv
    rcases (hp c hcg).2.2.2 with ⟨_,hdef⟩|⟨_,_,_,hca,_⟩
    · exact False.elim (adjacency_matrix_default_edge_not_in_graph n input g inf hm (hdef ▸ heold))
    · rw[heq,hca];exact undirected_edge_idempotent _ _
  have hsubedge (e:E) (he:evalid s.graph_in_state e):e∈g.graph_edges:=by
    obtain ⟨u,v,hs⟩:=hg.1 e he
    exact (hg.2.2.1.subgraph2_step_aux u v e hs).1
  refine ⟨by simpa only[hm.1.1] using hr.1,?_,?_,hg.1,?_,?_⟩
  · intro v
    exact (hall v).symm.trans (hm.2.1 v)
  · intro u v hu hv
    have hug:=adjacency_matrix_vertex_in_graph n input g inf u hm hu
    have hvg:=adjacency_matrix_vertex_in_graph n input g inf v hm hv
    rcases hr.2.2 u v hug hvg with ⟨w,hcell,hres,hin⟩|⟨_,hres⟩
    · have he:=(hcells u v w hm hg hc hsel hp).mp hcell
      have hnot:=(hm.2.2.2.2.1 _ (hsubedge _ he.1)).2.2.2
      rw[he.2] at hnot
      rcases hm.2.2.1 u v hu hv with hinf|hbound
      · exact False.elim (hnot (hin.symm.trans hinf))
      · exact Or.inr (by rw[hres];simpa only[hin] using hbound)
    · exact Or.inl hres
  · intro e he
    have hev:evalid s.graph_in_state e:=he
    have hb:=hm.2.2.2.2.1 e (hsubedge e he)
    have hu:=adjacency_matrix_vertex_in_graph n input g inf e.1 hm hb.1.1
    have hv:=adjacency_matrix_vertex_in_graph n input g inf e.2 hm hb.1.2
    refine ⟨hb.1,?_,?_,?_⟩
    · change s.graph_in_state.graph_weight e=matrix_entry result e.1 e.2
      rw[hlookup _ _ hu hv,hcanon e he,if_pos hev,hg.2.2.2 e]
    · change s.graph_in_state.graph_weight e=matrix_entry result e.2 e.1
      rw[hlookup _ _ hv hu,undirected_edge_comm e.2 e.1,hcanon e he,if_pos hev,hg.2.2.2 e]
    · rw[hg.2.2.2 e];exact hb.2.2.2
  · intro u v hu hv hne
    have hug:=adjacency_matrix_vertex_in_graph n input g inf u hm hu
    have hvg:=adjacency_matrix_vertex_in_graph n input g inf v hm hv
    have he:evalid s.graph_in_state (undirected_edge u v):=by
      by_contra he
      exact hne (by rw[hlookup u v hug hvg,if_neg he])
    obtain ⟨x,y,hs⟩:=hg.1 _ he
    have hstep:graph_step s.graph_in_state (undirected_edge u v) u v:=by
      refine ⟨he,hs.2.1,?_⟩
      rcases undirected_edge_connects u v with ⟨hu,hv⟩|⟨hu,hv⟩
      · exact Or.inl ⟨hu.symm,hv.symm⟩
      · exact Or.inr ⟨hv.symm,hu.symm⟩
    exact ⟨he,hstep,by rw[hlookup u v hug hvg,if_pos he,hg.2.2.2]⟩

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_adjacency_matrix_return_matrix_lib
