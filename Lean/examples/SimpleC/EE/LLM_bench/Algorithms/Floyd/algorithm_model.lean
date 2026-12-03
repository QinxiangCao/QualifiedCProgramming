import SimpleC.EE.LLM_bench.Algorithms.Floyd.concrete_graphs
import SimpleC.EE.LLM_bench.Algorithms.Floyd.iteration_model
namespace FloydAdjacencyMatrix2Darray
open AUXLib GraphLib MaxMinLib
open MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Floyd.iteration_model
set_option maxHeartbeats 1000000
structure state where
  dist : (Int×Int)→Option Int
def update_state (i j k:Int) (s:state):state:=
  ⟨fun uv=>if uv=(i,j) then Z_op_min (s.dist (i,j)) (Z_op_plus (s.dist (i,k)) (s.dist (k,j))) else s.dist uv⟩
def floyd_update_dist (i j k:Int):program state Unit:=update' (update_state i j k)
def floyd_j_from (_g:FloydGraph.G) (n k i j:Int):program state Unit:=range_iter j n (fun j _=>floyd_update_dist i j k) ()
def floyd_i_from (g:FloydGraph.G) (n k i:Int):program state Unit:=range_iter i n (fun i _=>floyd_j_from g n k i 0) ()
def floyd_k_from (g:FloydGraph.G) (n k:Int):program state Unit:=range_iter k n (fun k _=>floyd_i_from g n k 0) ()
def floyd_k_after (g:FloydGraph.G) (n k:Int):Unit→program state Unit:=fun _=>floyd_k_from g n (k+1)
def floyd_i_k_from (g:FloydGraph.G) (n k i:Int):program state Unit:=MonadLib.StateRelMonad.bind (floyd_i_from g n k i) (floyd_k_after g n k)
def floyd_i_k_after (g:FloydGraph.G) (n k i:Int):Unit→program state Unit:=fun _=>floyd_i_k_from g n k (i+1)
def floyd_j_i_k_from (g:FloydGraph.G) (n k i j:Int):program state Unit:=MonadLib.StateRelMonad.bind (floyd_j_from g n k i j) (floyd_i_k_after g n k i)
def floyd_indexed_program (g:FloydGraph.G) (n:Int):program state Unit:=floyd_k_from g n 0
def valid_size (n:Int):Prop:=0≤n ∧ n≤FloydGraph.max_vertices
def graph_has_size (g:FloydGraph.G) (n:Int):Prop:=g.vertex_count=n ∧ valid_size n
def floyd_no_negative_cycle (g:FloydGraph.G):Prop:=∀u p,valid_epath (P:=FloydGraph.PathData) g u p u→Z_op_le (some 0) (epath_weight g p)
def floyd_nonnegative_edges (g:FloydGraph.G):Prop:=∀e,FloydGraph.edge_valid g e→Z_op_le (some 0) (weight g e)
def k_inv (g:FloydGraph.G) (done:Int→Prop) (s:state):Prop:=∀u v,FloydGraph.vertex_valid g u→FloydGraph.vertex_valid g v→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v done (s.dist (u,v))
def floyd_initial_state (g:FloydGraph.G) (s:state):Prop:=k_inv g (fun _=>False) s
def floyd_shortest_state (g:FloydGraph.G) (s:state):Prop:=∀u v,FloydGraph.vertex_valid g u→FloydGraph.vertex_valid g v→min_value_weight_epath (P:=FloydGraph.PathData) g u v (s.dist (u,v))
def vertex_prefix (n:Int):Int→Prop:=fun v=>0≤v ∧ v<n
def i_inv (g:FloydGraph.G) (done:Int→Prop) (k i:Int) (s:state):Prop:=
  ∀u v,FloydGraph.vertex_valid g u→FloydGraph.vertex_valid g v→
  (u<i→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v (Sets.union done (Sets.singleton k)) (s.dist (u,v))) ∧
  (i≤u→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v done (s.dist (u,v)))
def j_inv (g:FloydGraph.G) (done:Int→Prop) (k i j:Int) (s:state):Prop:=
  ∀u v,FloydGraph.vertex_valid g u→FloydGraph.vertex_valid g v→
  ((u<i ∨ (u=i ∧ v<j))→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v (Sets.union done (Sets.singleton k)) (s.dist (u,v))) ∧
  ((i≤u ∧ (u≠i ∨ j≤v))→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v done (s.dist (u,v)))
theorem update_j_inv (g:FloydGraph.G) (hg:FloydGraph.graph_wf g) (hc:floyd_no_negative_cycle g)
    (done:Int→Prop) (k i j:Int) (hk:FloydGraph.vertex_valid g k) (hi:FloydGraph.vertex_valid g i) (hj:FloydGraph.vertex_valid g j)
    (s:state) (hs:j_inv g done k i j s):j_inv g done k i (j+1) (update_state i j k s):=by
  have hij:=(hs i j hi hj).2 ⟨le_refl _,Or.inr (le_refl _)⟩
  have hik:min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g i k done (s.dist (i,k)):=by
    by_cases he:k<j
    · exact (GraphLib.examples.floyd.floyd_warshall_update_end (g_valid:=hg) (non_neg_loop:=hc) done i k _).mpr ((hs i k hi hk).1 (Or.inr ⟨rfl,he⟩))
    · exact (hs i k hi hk).2 ⟨le_refl _,Or.inr (by omega)⟩
  have hkj:min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g k j done (s.dist (k,j)):=by
    by_cases he:k<i
    · exact (GraphLib.examples.floyd.floyd_warshall_update_start (g_valid:=hg) (non_neg_loop:=hc) done k j _).mpr ((hs k j hk hj).1 (Or.inl he))
    · exact (hs k j hk hj).2 ⟨by omega,Or.inr (le_refl _)⟩
  have hnew:=GraphLib.examples.floyd.floyd_warshall_step_spec (g_valid:=hg) (non_neg_loop:=hc) done i j k _ _ _ hij hik hkj
  intro u v hu hv
  by_cases he:(u,v)=(i,j)
  · obtain ⟨rfl,rfl⟩:=Prod.mk.inj he
    simp only[update_state,if_pos rfl]
    refine ⟨fun _=>hnew,?_⟩
    rintro ⟨_,hn|hn⟩
    · exact (hn rfl).elim
    · omega
  · change (_→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v _ (if (u,v)=(i,j) then _ else _)) ∧ (_→min_value_weight_epath_in_vset (P:=FloydGraph.PathData) g u v _ (if (u,v)=(i,j) then _ else _))
    rw[if_neg he]
    constructor
    · intro h
      apply (hs u v hu hv).1
      rcases h with h|⟨rfl,h⟩
      · exact Or.inl h
      · have hn:v≠j:=fun hv=>he (by rw[hv])
        exact Or.inr ⟨rfl,by omega⟩
    · rintro ⟨h,h'⟩
      apply (hs u v hu hv).2
      refine ⟨h,?_⟩
      rcases h' with h'|h'
      · exact Or.inl h'
      · exact Or.inr (by omega)
theorem j_program_preserves (g:FloydGraph.G) (hg:FloydGraph.graph_wf g) (hc:floyd_no_negative_cycle g)
    (done:Int→Prop) (n k i:Int) (hn:graph_has_size g n) (hk:FloydGraph.vertex_valid g k) (hi:FloydGraph.vertex_valid g i):
    Hoare (j_inv g done k i 0) (floyd_j_from g n k i 0) (fun _=>j_inv g done k i n):=by
  apply range_preserves 0 n _ _ hn.2.1
  intro j hj0 hj s a t hs ht
  change t=update_state i j k s at ht
  subst t
  exact update_j_inv g hg hc done k i j hk hi (by change 0≤j ∧ j<g.vertex_count;rw[hn.1];exact ⟨hj0,hj⟩) s hs
theorem i_program_step (g:FloydGraph.G) (hg:FloydGraph.graph_wf g) (hc:floyd_no_negative_cycle g)
    (done:Int→Prop) (n k i:Int) (hn:graph_has_size g n) (hk:FloydGraph.vertex_valid g k) (hi:FloydGraph.vertex_valid g i):
    Hoare (i_inv g done k i) (floyd_j_from g n k i 0) (fun _=>i_inv g done k (i+1)):=by
  intro s a t hs ht
  have hinit:j_inv g done k i 0 s:=by
    intro u v hu hv
    constructor
    · rintro (h|⟨_,h⟩)
      · exact (hs u v hu hv).1 h
      · have hh:=hv.1;omega
    · intro h;exact (hs u v hu hv).2 h.1
  have hend:=j_program_preserves g hg hc done n k i hn hk hi s a t hinit ht
  intro u v hu hv
  constructor
  · intro h
    apply (hend u v hu hv).1
    by_cases he:u<i
    · exact Or.inl he
    · exact Or.inr ⟨by omega,by have hh:=hv.2;rw[hn.1] at hh;exact hh⟩
  · intro h
    exact (hend u v hu hv).2 ⟨by omega,Or.inl (by omega)⟩
theorem k_program_step (g:FloydGraph.G) (hg:FloydGraph.graph_wf g) (hc:floyd_no_negative_cycle g)
    (done:Int→Prop) (n k:Int) (hn:graph_has_size g n) (hk:FloydGraph.vertex_valid g k):
    Hoare (k_inv g done) (floyd_i_from g n k 0) (fun _=>k_inv g (Sets.union done (Sets.singleton k))):=by
  intro s a t hs ht
  have hinit:i_inv g done k 0 s:=by
    intro u v hu hv
    exact ⟨fun h=>(by have hh:=hu.1;omega),fun _=>hs u v hu hv⟩
  have hi:=range_preserves 0 n (fun i _=>floyd_j_from g n k i 0) (i_inv g done k) hn.2.1
    (fun i hi hj=>i_program_step g hg hc done n k i hn hk (by change 0≤i ∧ i<g.vertex_count;rw[hn.1];exact ⟨hi,hj⟩))
  have hend:=hi s a t hinit ht
  intro u v hu hv
  exact (hend u v hu hv).1 (by have hh:=hu.2;rw[hn.1] at hh;exact hh)
theorem prefix_next (k:Int) (hk:0≤k):Sets.union (vertex_prefix k) (Sets.singleton k)=vertex_prefix (k+1):=by
  funext v
  apply propext
  change ((0≤v ∧ v<k) ∨ k=v) ↔ (0≤v ∧ v<k+1)
  omega
theorem indexed_preserves (g:FloydGraph.G) (hg:FloydGraph.graph_wf g) (hc:floyd_no_negative_cycle g)
    (n:Int) (hn:graph_has_size g n):
    Hoare (floyd_initial_state g) (floyd_indexed_program g n) (fun _=>k_inv g (vertex_prefix n)):=by
  intro s a t hs ht
  have hzero:vertex_prefix 0=(fun _=>False):=by
    funext v
    apply propext
    constructor
    · intro h
      have h1:=h.1
      have h2:=h.2
      omega
    · intro h
      exact h.elim
  have hi:=range_preserves 0 n (fun k _=>floyd_i_from g n k 0) (fun k=>k_inv g (vertex_prefix k)) hn.2.1 (by
    intro k hk0 hkn s a t hs ht
    have hh:=k_program_step g hg hc (vertex_prefix k) n k hn (by change 0≤k ∧ k<g.vertex_count;rw[hn.1];exact ⟨hk0,hkn⟩) s a t hs ht
    rw[prefix_next k hk0] at hh
    exact hh)
  have hinit:k_inv g (vertex_prefix 0) s:=by rw[hzero];exact hs
  exact hi s a t hinit ht
theorem valid_epath_end_valid (g:FloydGraph.G) (u v:Int) (es:List FloydGraph.E)
    (hn:es≠[]) (he:valid_epath (P:=FloydGraph.PathData) g u es v):FloydGraph.vertex_valid g v:=by
  induction es generalizing u with
  | nil=>exact (hn rfl).elim
  | cons e es ih=>
    obtain ⟨w,hs,ht⟩:=valid_epath_cons_inv g u e es v he
    by_cases hnil:es=[]
    · subst es
      have hw:=valid_epath_nil_inv g w v ht
      rw[←hw]
      exact hs.2.2.1
    · exact ih w hnil ht
theorem through_universe (g:FloydGraph.G) (u v:Int) (es:List FloydGraph.E):
    is_epath_through_vset (P:=FloydGraph.PathData) g u es v (FloydGraph.vertex_valid g)↔valid_epath (P:=FloydGraph.PathData) g u es v:=by
  constructor
  · exact And.left
  · intro he
    refine ⟨he,?_⟩
    intro xs ys z hxs hys hcat hp
    exact valid_epath_end_valid g u z xs hxs hp
theorem floyd_indexed_program_Hoare_correct (g:FloydGraph.G) (n:Int) (hg:FloydGraph.graph_wf g)
    (hc:floyd_no_negative_cycle g) (hn:graph_has_size g n):
    Hoare (floyd_initial_state g) (floyd_indexed_program g n) (fun _=>floyd_shortest_state g):=by
  intro s a t hs ht u v hu hv
  have hh:=indexed_preserves g hg hc n hn s a t hs ht u v hu hv
  have hp:vertex_prefix n=FloydGraph.vertex_valid g:=by funext x;unfold vertex_prefix FloydGraph.vertex_valid;rw[hn.1]
  rw[hp] at hh
  have he:(fun es=>is_epath_through_vset (P:=FloydGraph.PathData) g u es v (FloydGraph.vertex_valid g))=(fun es=>valid_epath (P:=FloydGraph.PathData) g u es v):=by
    funext es;exact propext (through_universe g u v es)
  unfold min_value_weight_epath_in_vset at hh
  rw[he] at hh
  exact hh
theorem floyd_nonnegative_edges_no_negative_cycle (g:FloydGraph.G) (he:floyd_nonnegative_edges g):floyd_no_negative_cycle g:=by
  have aux:∀es:List FloydGraph.E,∀u v,valid_epath (P:=FloydGraph.PathData) g u es v→Z_op_le (some 0) (epath_weight g es):=by
    intro es
    induction es with
    | nil=>intro u v hp;rw[epath_weight_nil];exact Z_op_le_refl _
    | cons e es ih=>
      intro u v hp
      obtain ⟨w,hs,ht⟩:=valid_epath_cons_inv g u e es v hp
      have hw:=he e (GraphLib.step_evalid g e u w hs)
      have hh:=Z_op_plus_mono _ _ _ _ hw (ih w v ht)
      rw[Z_op_plus_O_l] at hh
      rw[epath_weight_cons]
      exact hh
  intro u es hp
  exact aux es u u hp
end FloydAdjacencyMatrix2Darray
