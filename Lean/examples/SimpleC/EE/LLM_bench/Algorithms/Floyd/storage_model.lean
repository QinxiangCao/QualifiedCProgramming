import SimpleC.EE.LLM_bench.Algorithms.Floyd.algorithm_model
import SimpleC.EE.LLM_bench.Algorithms.Floyd.observation_model
import SimpleC.EE.QCP_demos_LLM.graph_matrix_lib
namespace FloydAdjacencyMatrix2Darray
open AUXLib GraphLib MaxMinLib
open MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Floyd.iteration_model
set_option maxHeartbeats 1000000
def matrix_distance (rows:List (List Int)) (u v:Int):Option Int:=FloydGraph.matrix_distance rows u v
def state_of_matrix (rows:List (List Int)):state:=⟨fun uv=>matrix_distance rows uv.1 uv.2⟩
def storage_index (i:Int):Prop:=0≤i ∧ i<FloydGraph.max_vertices
def physical_cell (rows:List (List Int)) (u v:Int):Int:=Znth v (Znth u rows []) FloydGraph.infinity
def state_model (rows:List (List Int)) (s:state):Prop:=∀u v,storage_index u→storage_index v→
    abstract_distance_nonnegative (s.dist (u,v)) ∧ physical_cell rows u v=distance_as_observed_cell (s.dist (u,v))
def matrix_model (g:FloydGraph.G) (rows:List (List Int)):Prop:=FloydGraph.matrix_graph_model g rows
def matrix_shape (rows:List (List Int)):Prop:=FloydGraph.matrix_shape FloydGraph.max_vertices rows
def matrix_values_safe (rows:List (List Int)):Prop:=∀i j,storage_index i→storage_index j→0≤physical_cell rows i j ∧ physical_cell rows i j≤FloydGraph.infinity
def graph_storage_size (_g:FloydGraph.G):Int:=FloydGraph.max_vertices
def graph_matrix_model (g:FloydGraph.G) (rows:List (List Int)):Prop:=matrix_model g rows ∧ matrix_shape rows ∧ matrix_values_safe rows
def matrix_storage_size:Int:=FloydGraph.max_vertices
def matrix_rows_model (rows:List (List Int)):Prop:=matrix_shape rows ∧ matrix_values_safe rows
def floyd_init_matrix (g:FloydGraph.G) (rows:List (List Int)):Prop:=floyd_initial_state g (state_of_matrix rows)
def floyd_shortest_matrix (g:FloydGraph.G) (rows:List (List Int)):Prop:=matrix_shape rows ∧ matrix_values_safe rows ∧ ∃s:state,state_model rows s ∧ floyd_shortest_state g s
theorem cell_default (rows:List (List Int)) (default:List Int) (i j:Int) (hs:matrix_shape rows)
    (hi:storage_index i) (hj:storage_index j):Znth j (Znth i rows default) 0=physical_cell rows i j:=by
  rw[Znth_indep rows i default [] (by rw[hs.1];exact hi)]
  exact Znth_indep (Znth i rows []) j 0 FloydGraph.infinity (by rw[hs.2 i hi];exact hj)
theorem matrix_values_safe_Znth_default (rows:List (List Int)) (default:List Int) (r c:Int)
    (hs:matrix_shape rows) (hv:matrix_values_safe rows)
    (h:(0≤r ∧ r<FloydGraph.max_vertices) ∧ 0≤c ∧ c<FloydGraph.max_vertices):
    0≤Znth c (Znth r rows default) 0 ∧ Znth c (Znth r rows default) 0≤FloydGraph.infinity:=by
  rw[cell_default rows default r c hs h.1 h.2]
  exact hv r c h.1 h.2
def updated_matrix (rows:List (List Int)) (i j value:Int):List (List Int):=
  replace_Znth i (replace_Znth j value (Znth i rows [])) rows
theorem update_shape (rows:List (List Int)) (i j value:Int) (hs:matrix_shape rows)
    (hi:storage_index i):matrix_shape (updated_matrix rows i j value):=by
  constructor
  · rw[updated_matrix,Zlength_replace_Znth];exact hs.1
  · intro r hr
    unfold updated_matrix
    by_cases he:i=r
    · subst r
      rw[Znth_replace_Znth_Same [] rows i _ (by rw[hs.1];exact hi),Zlength_replace_Znth]
      exact hs.2 i hi
    · rw[Znth_replace_Znth_Diff [] rows i r _ (by rw[hs.1];exact hi) (by rw[hs.1];exact hr) he]
      exact hs.2 r hr
theorem update_cell (rows:List (List Int)) (i j value u v:Int) (hs:matrix_shape rows)
    (hi:storage_index i) (hj:storage_index j) (hu:storage_index u) (hv:storage_index v):
    physical_cell (updated_matrix rows i j value) u v=if (u,v)=(i,j) then value else physical_cell rows u v:=by
  unfold physical_cell updated_matrix
  by_cases he:u=i
  · subst u
    rw[Znth_replace_Znth_Same [] rows i _ (by rw[hs.1];exact hi)]
    by_cases hvj:v=j
    · subst v
      rw[Znth_replace_Znth_Same FloydGraph.infinity (Znth i rows []) j value (by rw[hs.2 i hi];exact hj),if_pos rfl]
    · rw[Znth_replace_Znth_Diff FloydGraph.infinity (Znth i rows []) j v value (by rw[hs.2 i hi];exact hj) (by rw[hs.2 i hi];exact hv) (Ne.symm hvj),if_neg (by intro h;exact hvj (Prod.mk.inj h).2)]
  · rw[Znth_replace_Znth_Diff [] rows i u _ (by rw[hs.1];exact hi) (by rw[hs.1];exact hu) (Ne.symm he),if_neg (by intro h;exact he (Prod.mk.inj h).1)]
theorem update_values (rows:List (List Int)) (i j value:Int) (hs:matrix_shape rows) (hv:matrix_values_safe rows)
    (hi:storage_index i) (hj:storage_index j) (hval:0≤value ∧ value≤FloydGraph.infinity):matrix_values_safe (updated_matrix rows i j value):=by
  intro u v hu hw
  rw[update_cell rows i j value u v hs hi hj hu hw]
  split_ifs
  · exact hval
  · exact hv u v hu hw
theorem state_of_matrix_model__spec_result (rows:List (List Int)) (hv:matrix_values_safe rows):state_model rows (state_of_matrix rows):=by
  intro u v hu hw
  have hh:=hv u v hu hw
  change abstract_distance_nonnegative (FloydGraph.cell_as_distance (physical_cell rows u v)) ∧ physical_cell rows u v=distance_as_observed_cell (FloydGraph.cell_as_distance (physical_cell rows u v))
  unfold FloydGraph.cell_as_distance
  split_ifs with he
  · simp only[abstract_distance_nonnegative,distance_as_observed_cell]
    exact ⟨trivial,he⟩
  · simp only[abstract_distance_nonnegative,distance_as_observed_cell]
    rw[if_pos (by omega)]
    exact ⟨hh.1,rfl⟩
theorem matrix_model_nonnegative_edges (g:FloydGraph.G) (rows:List (List Int)) (hm:matrix_model g rows)
    (hv:matrix_values_safe rows):floyd_nonnegative_edges g:=by
  intro e he
  have hu:storage_index e.1:=by exact ⟨he.1.1,lt_of_lt_of_le he.1.2 hm.1.2⟩
  have hw:storage_index e.2:=by exact ⟨he.2.1.1,lt_of_lt_of_le he.2.1.2 hm.1.2⟩
  change Z_op_le (some 0) (g.edge_weight e.1 e.2)
  rw[hm.2.2.2 e.1 e.2 he.1 he.2.1]
  change Z_op_le (some 0) (FloydGraph.cell_as_distance (physical_cell rows e.1 e.2))
  unfold FloydGraph.cell_as_distance
  split_ifs
  · trivial
  · exact (hv e.1 e.2 hu hw).1
theorem state_model_update (rows:List (List Int)) (s:state) (i j k:Int) (hs:matrix_shape rows)
    (hm:state_model rows s) (hi:storage_index i) (hj:storage_index j) (hk:storage_index k)
    (hbetter:physical_cell rows i k+physical_cell rows k j<physical_cell rows i j):
    state_model (updated_matrix rows i j (physical_cell rows i k+physical_cell rows k j)) (update_state i j k s):=by
  have ha:=hm i j hi hj
  have hb:=hm i k hi hk
  have hc:=hm k j hk hj
  intro u v hu hv
  rw[update_cell rows i j _ u v hs hi hj hu hv]
  by_cases he:(u,v)=(i,j)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
    simp only[update_state,if_pos rfl]
    refine ⟨relax_nonnegative _ _ _ ha.1 hb.1 hc.1,?_⟩
    rw[hb.2,hc.2]
    exact (observed_update _ _ _ ha.1 hb.1 hc.1 (by rw[←ha.2,←hb.2,←hc.2];exact hbetter)).symm
  · simp only[update_state,if_neg he]
    exact hm u v hu hv
theorem state_model_no_update (rows:List (List Int)) (s:state) (i j k:Int)
    (hm:state_model rows s) (hi:storage_index i) (hj:storage_index j) (hk:storage_index k)
    (hno:physical_cell rows k j≥FloydGraph.infinity ∨ physical_cell rows i k≥FloydGraph.infinity ∨ physical_cell rows i k+physical_cell rows k j≥physical_cell rows i j):
    state_model rows (update_state i j k s):=by
  have ha:=hm i j hi hj
  have hb:=hm i k hi hk
  have hc:=hm k j hk hj
  intro u v hu hv
  by_cases he:(u,v)=(i,j)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
    simp only[update_state,if_pos rfl]
    refine ⟨relax_nonnegative _ _ _ ha.1 hb.1 hc.1,?_⟩
    rw[ha.2]
    exact (observed_no_update _ _ _ ha.1 hb.1 hc.1 (by rw[←ha.2,←hb.2,←hc.2];exact hno)).symm
  · simp only[update_state,if_neg he]
    exact hm u v hu hv
theorem safe_update_next (rows nextrows:List (List Int)) (i j k:Int) (next:program state Unit) (X:Unit→state→Prop)
    (hm:∀s,state_model rows s→state_model nextrows (update_state i j k s))
    (h:safeExec (state_model rows) (MonadLib.StateRelMonad.bind (floyd_update_dist i j k) (fun _=>next)) X):
    safeExec (state_model nextrows) next X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨update_state i j k s,hm s hs,?_⟩
  intro a t ht
  exact hx a t ⟨(),update_state i j k s,rfl,ht⟩
theorem safe_step (rows:List (List Int)) (g:FloydGraph.G) (n k i j:Int) (X:Unit→state→Prop) (hj:j<n)
    (h:safeExec (state_model rows) (floyd_j_i_k_from g n k i j) X):
    safeExec (state_model rows) (MonadLib.StateRelMonad.bind (floyd_update_dist i j k) (fun _=>floyd_j_i_k_from g n k i (j+1))) X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨s,hs,?_⟩
  intro a t hh
  obtain ⟨_,u,hu,_,v,hv,ht⟩:=hh
  apply hx a t
  refine ⟨(),v,?_,ht⟩
  exact (range_step_iff j n (fun j _=>floyd_update_dist i j k) () () s v hj).mpr ⟨(),u,hu,hv⟩
theorem safe_start_i (rows:List (List Int)) (g:FloydGraph.G) (n k i:Int) (X:Unit→state→Prop) (hi:i<n)
    (h:safeExec (state_model rows) (floyd_i_k_from g n k i) X):
    safeExec (state_model rows) (floyd_j_i_k_from g n k i 0) X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨s,hs,?_⟩
  intro a t hh
  obtain ⟨_,u,hu,_,v,hv,ht⟩:=hh
  apply hx a t
  refine ⟨(),v,?_,ht⟩
  exact (range_step_iff i n (fun i _=>floyd_j_from g n k i 0) () () s v hi).mpr ⟨(),u,hu,hv⟩
theorem safe_start_k (rows:List (List Int)) (g:FloydGraph.G) (n k:Int) (X:Unit→state→Prop) (hk:k<n)
    (h:safeExec (state_model rows) (floyd_k_from g n k) X):
    safeExec (state_model rows) (floyd_i_k_from g n k 0) X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨s,hs,?_⟩
  intro a t hh
  obtain ⟨_,u,hu,ht⟩:=hh
  exact hx a t ((range_step_iff k n (fun k _=>floyd_i_from g n k 0) () a s t hk).mpr ⟨(),u,hu,ht⟩)
theorem safe_done_j (rows:List (List Int)) (g:FloydGraph.G) (n k i j:Int) (X:Unit→state→Prop) (hj:n≤j)
    (h:safeExec (state_model rows) (floyd_j_i_k_from g n k i j) X):
    safeExec (state_model rows) (floyd_i_k_from g n k (i+1)) X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨s,hs,?_⟩
  intro a t ht
  exact hx a t ⟨(),s,(range_done_iff j n (fun j _=>floyd_update_dist i j k) () () s s hj).mpr ⟨rfl,rfl⟩,ht⟩
theorem safe_done_i (rows:List (List Int)) (g:FloydGraph.G) (n k i:Int) (X:Unit→state→Prop) (hi:n≤i)
    (h:safeExec (state_model rows) (floyd_i_k_from g n k i) X):
    safeExec (state_model rows) (floyd_k_from g n (k+1)) X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨s,hs,?_⟩
  intro a t ht
  exact hx a t ⟨(),s,(range_done_iff i n (fun i _=>floyd_j_from g n k i 0) () () s s hi).mpr ⟨rfl,rfl⟩,ht⟩
theorem safe_done_k (rows:List (List Int)) (g:FloydGraph.G) (n k:Int) (X:Unit→state→Prop) (hk:n≤k)
    (h:safeExec (state_model rows) (floyd_k_from g n k) X):
    safeExec (state_model rows) (ret ()) X:=by
  obtain ⟨s,hs,hx⟩:=h
  refine ⟨s,hs,?_⟩
  intro a t ht
  exact hx a t ((range_done_iff k n (fun k _=>floyd_i_from g n k 0) () a s t hk).mpr ht)
end FloydAdjacencyMatrix2Darray
