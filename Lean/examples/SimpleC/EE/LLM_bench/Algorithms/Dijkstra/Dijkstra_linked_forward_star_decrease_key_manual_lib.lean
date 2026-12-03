import Mathlib.Data.Fintype.Card
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_proof_lib
namespace DijkstraDecreaseKey
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
noncomputable section

theorem heap_representation_size_le_bound {M:partial_map} {keys datas poses:List Int} {n size:Int}
    (h:heap_representation M keys datas poses n size):size≤n:=by
  have hn:=h.2.2.2.2.1
  have hv:=h.2.2.2.2.2.2.1
  have hu:=h.2.2.1.2.2.1
  let f : Fin size.toNat → Fin n.toNat := fun i =>
    ⟨(Znth (i.val:Int) datas 0).toNat,by
      have hb:=hv (i.val:Int) (by have hi:=i.isLt;omega)
      omega⟩
  have hf:Function.Injective f:=by
    intro i j hij
    have he:=congrArg Fin.val hij
    have hi:=hv (i.val:Int) (by have hb:=i.isLt;omega)
    have hj:=hv (j.val:Int) (by have hb:=j.isLt;omega)
    have hz:Znth (i.val:Int) datas 0=Znth (j.val:Int) datas 0:=by
      change (Znth (i.val:Int) datas 0).toNat=(Znth (j.val:Int) datas 0).toNat at he
      omega
    have heq:=hu (i.val:Int) (j.val:Int) (by have hb:=i.isLt;omega) (by have hb:=j.isLt;omega) hz
    apply Fin.ext;omega
  have hc:=Fintype.card_le_of_injective f hf
  simp only [Fintype.card_fin] at hc
  omega

theorem dijkstra_dk_edge_loop_state_write {g:G} {m src u d e:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M:partial_map}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e) (hne:e≠ -1)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hp:dijkstra_dk_map_edge_phase_state g src u d e hv tv wv nv vs values M):
    dijkstra_dk_map_edge_loop_state g src vs u d e (replace_Znth (Znth e tv 0) (d+Znth e wv 0) values) M:=by
  have hf:=current_edge_facts hm hs.2.1 (dijkstra_dk_phase_chain hp hne) he
  have hb:=dijkstra_dk_map_edge_phase_candidate_bounds hm he hne hs hp
  refine ⟨⟨hs.1.1,hs.1.2.1,hs.1.2.2.1,?_,?_,hs.1.2.2.2.2.2⟩,hs.2.1,?_,hs.2.2.2⟩
  · unfold vector_shape;rw [Zlength_replace_Znth];exact hs.1.2.2.2.1
  · exact dist_values_safe_replace_Znth hs.1.2.2.2.1 hs.1.2.2.2.2.1 hf.target_storage ⟨hb.1,by omega⟩
  · have hne':u≠Znth e tv 0:=by
      intro hh
      have ht:=hf.step;rw [←hh] at ht
      exact GraphLib.no_self_loop g _ u hm.1 ht
    rw [dist_cell_replace_Znth_diff hs.1.2.2.2.1 hf.target_storage hf.u_storage hne']
    exact hs.2.2.1

theorem dijkstra_dk_edge_loop_state_after_update {g:G} {m src u d e v c:Int} {hv tv wv nv:List Int}
    {vs:Int→Prop} {values:List Int} {M M':partial_map} {X:Unit→state→Prop}
    (hm:forward_star_model g m hv tv wv nv) (he:edge_index m e)
    (hs:dijkstra_dk_map_edge_loop_state g src vs u d e values M)
    (hr:dijkstra_dk_map_after_relax_refines g src u d e v c hv tv wv nv vs values M X)
    (hmap:dk_map_queue_update_or_push_result_any M M' v c):
    dijkstra_dk_map_edge_loop_state g src vs u d (Znth e nv 0) values M':=by
  have hl:=dijkstra_dk_map_edge_loop_state_next hm he hs
  exact ⟨⟨hl.1.1,hl.1.2.1,hl.1.2.2.1,hl.1.2.2.2.1,hl.1.2.2.2.2.1,
    map_queue_exact_items_valid (hr.2 M' hmap).1⟩,hl.2⟩
end
end DijkstraDecreaseKey
