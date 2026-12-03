import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_forest_lib
namespace KruskalUnionFind
open AUXLib SumLib GraphLib GraphLib.undirected.tree MaxMinLib MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
noncomputable section

theorem greedy_init (g:G) (he:KruskalEnv g) : kruskal_greedy_invariant g (KruskalUnionFind.initSt g) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro u hp
    obtain ⟨p,hp,hne⟩ := hp
    cases p with
    | nil => exact hne rfl
    | cons e es =>
      obtain ⟨v,hs,_⟩ := valid_epath_cons_inv _ u e es u hp.1
      exact List.not_mem_nil hs.1
  · obtain ⟨y,hy⟩ := connected_have_mst_concrete g he.1 he.2
    refine ⟨y,hy,⟨?_,?_⟩⟩
    · intro v hv; exact (hy.1.2.2.subgraph_vertex v).mpr hv
    · intro u v e hs; exact (List.not_mem_nil hs.1).elim
  · intro e he; exact (List.not_mem_nil he).elim
  · refine ⟨fun _ => Iff.rfl,?_⟩
    intro u v e hs; exact (List.not_mem_nil hs.1).elim

theorem greedy_add (g:G) (s t:St) (u v:V) (e:E) (hg:gvalid g)
    (hi:kruskal_greedy_invariant g s)
    (hs:step_aux g e u v) (ha:addEdge s.graph_in_state t.graph_in_state u v e)
    (hm:min_object_of_subset Z_op_le (state_selectable_edge g s) (weight g) e) :
    kruskal_greedy_invariant g t := by
  obtain ⟨hn,hex,hvalid,hsub⟩ := hi
  have hx := kruskal_step_concrete g hg s.graph_in_state t.graph_in_state u v e
    ⟨hvalid,hn,hex⟩ hs ha hm
  refine ⟨hx.1,hx.2,addEdge_gvalid_concrete _ _ _ _ _ hvalid ha,⟨?_,?_⟩⟩
  · intro z
    exact (addEdge2_vvalid_iff _ _ u v e ((hsub.subgraph_vertex u).mpr (step_vvalid1 g e u v hs))
      ((hsub.subgraph_vertex v).mpr (step_vvalid2 g e u v hs)) ha z).trans (hsub.subgraph_vertex z)
  · intro x y a hstep
    rcases (ha.addEdge_step_aux x y a).mp hstep with hh | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hsub.subgraph_step_aux x y a hh
    · exact hs
    · exact step_sym g _ _ _ hs

theorem greedy_body (g:G) (hg:gvalid g) :
    Hoare (kruskal_greedy_invariant g) (Kruskal_body g) (fun _ => kruskal_greedy_invariant g) := by
  intro s r t hi hc
  obtain ⟨e,s1,⟨hm,hs1⟩,⟨u,v⟩,s2,⟨hs,hs2⟩,ha⟩ := hc
  subst s1; subst s2
  exact greedy_add g s t u v e hg hi hs ha hm

theorem greedy_exit (g:G) (s:St) (hg:gvalid g) (hi:kruskal_greedy_invariant g s)
    (hn:¬∃e,state_selectable_edge g s e) : is_mst (P:=P) g s.graph_in_state := by
  classical
  obtain ⟨hno,⟨y,hm,hs⟩,hh,hv⟩ := hi
  have hcover : ∀e,evalid y e → evalid s.graph_in_state e := by
    intro e he
    by_contra hn'
    exact hn ⟨e,mst_missing_selectable g s.graph_in_state y e hg hh hm hs he hn'⟩
  have ht : tree (P:=P) s.graph_in_state := by
    apply tree_decide
    · exact edge_cover_connected _ _ hh hm.1.1 hs (tree_connected y hm.1.2.1) hcover
    · rintro ⟨u,p,hne,hp⟩; exact hno u ⟨p,hp,hne⟩
  apply mst_from_full_subtree g s.graph_in_state y hg hh ht hm hs
  have hp : (bijective_listV s.graph_in_state).Perm (bijective_listV g) := by
    apply (List.perm_ext_iff_of_nodup (bijective_listV_NoDup _ hh) (bijective_listV_NoDup _ hg)).mpr
    intro v
    exact (bijective_vertices _ hh v).trans ((hv.subgraph_vertex v).trans (bijective_vertices _ hg v).symm)
  exact congrArg (fun n:Nat => (n:Int)) hp.length_eq

theorem Hoare_whileP_concrete {S:Type} (cond:S → Prop) (body:program S Unit) (I:S → Prop)
    (hb:Hoare (fun s => I s ∧ cond s) body (fun _ => I)) :
    Hoare I (whileP cond body) (fun _ s => I s ∧ ¬cond s) := by
  apply Hoare_Rec_prog
  intro W hw s r t hi hc
  rcases hc with hc | hc
  · obtain ⟨a,s1,⟨hcond,hs1⟩,b,s2,hbody,hrec⟩ := hc
    subst s1
    exact hw s2 r t (hb s b s2 ⟨hi,hcond⟩ hbody) hrec
  · obtain ⟨a,s1,⟨hn,hs1⟩,hr,ht⟩ := hc
    subst s1; subst t
    exact ⟨hi,hn⟩

theorem Kruskal_correct_concrete (g:G) (he:KruskalEnv g) :
    Hoare (KruskalUnionFind.initStPred g) (KruskalProg g)
      (fun _ s => is_mst (P:=P) g s.graph_in_state) := by
  intro s r t hs hc
  have hi : kruskal_greedy_invariant g s := hs.symm ▸ greedy_init g he
  have hbody : Hoare (fun s => kruskal_greedy_invariant g s ∧ ∃e,state_selectable_edge g s e)
      (Kruskal_body g) (fun _ => kruskal_greedy_invariant g) :=
    fun s r t h => greedy_body g he.1 s r t h.1
  have hh := Hoare_whileP_concrete _ _ _ hbody s r t hi hc
  exact greedy_exit g t he.1 hh.1 hh.2
end
end KruskalUnionFind
