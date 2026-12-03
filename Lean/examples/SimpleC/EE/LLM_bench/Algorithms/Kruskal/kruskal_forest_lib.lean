import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_mst_lib
namespace KruskalUnionFind
open AUXLib SumLib GraphLib GraphLib.undirected.tree GraphLib.undirected.undirected_basic
open MaxMinLib MonadLib.StateRelMonad
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
noncomputable section

theorem vertex_count_positive (g:G) (x:V) (hx:vvalid g x) : 0<KruskalUnionFind.graph_vertex_count g := by
  have hm : x∈valid_vertices g := List.mem_dedup.mpr hx
  cases he : valid_vertices g with
  | nil => rw [he] at hm; exact (List.not_mem_nil hm).elim
  | cons a xs =>
    change 0<Zlength (valid_vertices g)
    rw [he]
    simp only [Zlength,List.length_cons,Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one]
    omega

theorem mst_missing_selectable (g h y:G) (e:E) (hg:gvalid g) (hh:gvalid h)
    (hm:is_mst (P:=P) g y) (hs:subgraph2 h y) (he:evalid y e) (hne:¬evalid h e) :
    graph_selectable_edge g h e := by
  obtain ⟨a,b,hab⟩ := no_empty_edge y e hm.1.1 he
  have hag := hm.1.2.2.subgraph_step_aux a b e hab
  refine ⟨step_evalid g e a b hag,?_⟩
  intro u v huv hr
  have hy : step_aux y e u v := by
    rcases GraphLib.step_aux_unique_undirected g e u v a b hg huv hag with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact hab
    · exact step_sym y _ _ _ hab
  obtain ⟨p,hp⟩ := reachable_valid_epath (P:=P) h u v hr
  have hw : reachable_without h e u v :=
    valid_epath_reachable_without h u v p e hp (fun hin => hne (epath_edges h u v p hp e hin))
  exact tree_edge_is_bridge y (g_valid:=hm.1.1) (g_tree:=hm.1.2.1) u v e hy
    (sub_reachable_without h y (g_valid1:=hh) hs.subgraph2_step_aux e u v hw)

theorem edge_cover_connected (h y:G) (hh:gvalid h) (hy:gvalid y) (hs:subgraph2 h y)
    (hc:connected y) (hcover:∀e,evalid y e → evalid h e) : connected h := by
  intro u v hu hv
  apply sub_reachable y h (g_valid1:=hy) ?_ u v
    (hc u v (hs.subgraph2_vertex u hu) (hs.subgraph2_vertex v hv))
  intro x z e hes
  obtain ⟨a,b,hab⟩ := no_empty_edge h e hh (hcover e (step_evalid y e x z hes))
  rcases GraphLib.step_aux_unique_undirected y e x z a b hy hes
    (hs.subgraph2_step_aux a b e hab) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hab
  · exact step_sym h _ _ _ hab

theorem tree_distinct_size (y:G) (hy:gvalid y) (ht:tree (P:=P) y)
    (hpos:0<KruskalUnionFind.graph_vertex_count y) :
    KruskalUnionFind.graph_vertex_count y-1=KruskalUnionFind.graph_edge_count y := by
  have hn : (valid_vertices y).Nodup := List.nodup_dedup _
  have hv : ∀x,x∈valid_vertices y ↔ vvalid y x := fun x => List.mem_dedup
  cases he : valid_vertices y with
  | nil => change 0<Zlength (valid_vertices y) at hpos; rw [he] at hpos; norm_num [Zlength] at hpos
  | cons r vs =>
    have hr : vvalid y r := (hv r).mp (he ▸ List.mem_cons_self)
    obtain ⟨es,hparents,hes,hlen⟩ := parent_edges_for_vertices y (g_valid:=hy) (g_tree:=ht) r vs hr
      (he ▸ hn) (fun x hx => (hv x).mp (he ▸ List.mem_cons.mpr (Or.inr hx)))
    have hp : es.Perm (valid_edges y) := by
      apply (List.perm_ext_iff_of_nodup hes (List.nodup_dedup _)).mpr
      intro e
      constructor
      · intro hmem
        obtain ⟨x,_,p,w,_,hs⟩ := parent_edge_rel_of_edge_in_list y r vs es e hparents hmem
        exact List.mem_dedup.mpr (step_evalid y e w x hs)
      · intro hmem
        obtain ⟨x,hxr,hx,hparent⟩ := edge_has_parent_vertex y (g_valid:=hy) (g_tree:=ht) r e hr (List.mem_dedup.mp hmem)
        have hxs := (hv x).mpr hx
        rw [he,List.mem_cons] at hxs
        exact parent_edge_rel_of_vertex_in_list y (g_valid:=hy) (g_tree:=ht) r vs es x e hparents
          (hxs.resolve_left hxr) hparent
    change Zlength (valid_vertices y)-1=Zlength (valid_edges y)
    rw [he]
    have hh : Zlength es=Zlength (valid_edges y) := congrArg (fun n:Nat => (n:Int)) hp.length_eq
    simp only [Zlength,List.length_cons,Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one] at *
    omega

theorem vertex_count_eq (g h:G) (hv:∀v,vvalid g v ↔ vvalid h v) :
    KruskalUnionFind.graph_vertex_count g=KruskalUnionFind.graph_vertex_count h := by
  have hp : (valid_vertices g).Perm (valid_vertices h) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (List.nodup_dedup _)).mpr
    intro v
    exact List.mem_dedup.trans ((hv v).trans List.mem_dedup.symm)
  exact congrArg (fun n:Nat => (n:Int)) hp.length_eq

theorem forest_progress (g h:G) (hg:gvalid g) (hh:gvalid h)
    (hext:forest_has_mst_extension g h) (hvertices:subgraph_vertex_eq h g) :
    (∃e,graph_selectable_edge g h e) ↔
      KruskalUnionFind.graph_edge_count h<KruskalUnionFind.graph_vertex_count g-1 := by
  classical
  obtain ⟨y,hm,hs⟩ := hext
  have hsubset : valid_edges h⊆valid_edges y := by
    intro e he
    exact List.mem_dedup.mpr (sub_evalid h y (g_valid1:=hh) hs.subgraph2_step_aux e (List.mem_dedup.mp he))
  have hstop : (¬∃e,graph_selectable_edge g h e) ↔
      KruskalUnionFind.graph_edge_count y≤KruskalUnionFind.graph_edge_count h := by
    constructor
    · intro hn
      have hsub : valid_edges y⊆valid_edges h := by
        intro e he
        apply List.mem_dedup.mpr
        by_contra hmissing
        exact hn ⟨e,mst_missing_selectable g h y e hg hh hm hs (List.mem_dedup.mp he) hmissing⟩
      exact Int.ofNat_le.mpr (List.Subperm.length_le (List.subperm_of_subset (List.nodup_dedup _) hsub))
    · intro hle ⟨e,he,hcross⟩
      have hp : (valid_edges h).Perm (valid_edges y) :=
        (List.subperm_of_subset (List.nodup_dedup _) hsubset).perm_of_length_le (Int.ofNat_le.mp hle)
      have hc := edge_cover_connected h y hh hm.1.1 hs (tree_connected y hm.1.2.1)
        (fun a ha => List.mem_dedup.mp (hp.mem_iff.mpr (List.mem_dedup.mpr ha)))
      obtain ⟨u,v,huv⟩ := no_empty_edge g e hg he
      exact hcross u v huv (hc u v ((hvertices.subgraph_vertex u).mpr (step_vvalid1 g e u v huv))
        ((hvertices.subgraph_vertex v).mpr (step_vvalid2 g e u v huv)))
  by_cases hpos : 0<KruskalUnionFind.graph_vertex_count g
  · have hv := vertex_count_eq y g hm.1.2.2.subgraph_vertex
    have hsz := tree_distinct_size y hm.1.1 hm.1.2.1 (by omega)
    constructor
    · intro hex; by_contra hle; exact hstop.mpr (by omega) hex
    · intro hlt; by_contra hn; have := hstop.mp hn; omega
  · constructor
    · rintro ⟨e,he,_⟩
      obtain ⟨u,v,huv⟩ := no_empty_edge g e hg he
      exact (hpos (vertex_count_positive g u (step_vvalid1 g e u v huv))).elim
    · intro hlt
      have hn : 0≤KruskalUnionFind.graph_edge_count h := Int.ofNat_zero_le _
      omega
end
end KruskalUnionFind
