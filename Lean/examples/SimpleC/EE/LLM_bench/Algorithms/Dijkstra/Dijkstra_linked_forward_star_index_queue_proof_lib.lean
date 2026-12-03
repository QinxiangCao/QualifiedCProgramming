import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_lib
import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_decrease_key_correctness
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
namespace DijkstraIndexQueue
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad GraphLib MaxMinLib
open DijkstraGraph (infinity graph_wf E)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
noncomputable section
set_option maxHeartbeats 600000

theorem queue_pop_spec {q q':Queue} {u d:Int} (h:index_queue_pop_result q q' u d):
    multiset_minimum q (heap_item d u) ∧ q'=multiset_remove q (heap_item d u):=by
  obtain ⟨p,rfl,hm,hr⟩:=h;exact ⟨hm,hr⟩

theorem queue_pop_properties {q q':Queue} {u d:Int} (h:index_queue_pop_result q q' u d):
    (d,u)∈mlist q ∧ (∀x∈mlist q,d≤x.1) ∧ multiset_size q'=multiset_size q-1 ∧
    List.Perm (mlist q) ((d,u)::mlist q'):=by
  obtain ⟨hm,rfl⟩:=queue_pop_spec h
  obtain ⟨hs,hperm⟩:=(multiset_remove_spec q (heap_item d u)).1 hm.1
  exact ⟨hm.1,hm.2,hs,hperm⟩

theorem queue_pop_mem_iff {q q':Queue} {u d:Int} {x:Int×Int}
    (h:index_queue_pop_result q q' u d) (hn:(mlist q).Nodup):
    x∈mlist q' ↔ x∈mlist q ∧ x≠(d,u):=by
  have hp:=(queue_pop_properties h).2.2.2
  have hnd:=List.nodup_cons.mp (hp.nodup_iff.mp hn)
  constructor
  · intro hx
    exact ⟨hp.mem_iff.mpr (List.mem_cons_of_mem _ hx),fun he=>hnd.1 (he ▸ hx)⟩
  · rintro ⟨hx,hne⟩
    exact (List.mem_cons.mp (hp.mem_iff.mp hx)).resolve_left hne

theorem heap_queue_pop_items_valid {g:G} {q q':Queue} {u d:Int}
    (hv:heap_queue_items_valid g q) (h:index_queue_pop_result q q' u d):heap_queue_items_valid g q':=by
  intro x hx
  exact hv x ((queue_pop_properties h).2.2.2.mem_iff.mpr (List.mem_cons_of_mem _ hx))

theorem heap_queue_pop_stale {g:G} {vs:Int→Prop} {values:List Int} {q q':Queue} {u d:Int}
    (h:heap_queue_refines_unvisited_dist g vs values q) (hp:index_queue_pop_result q q' u d)
    (hstale:d≠dist_cell values u):heap_queue_refines_unvisited_dist g vs values q':=by
  have hnd:=(List.nodup_cons.mp ((queue_pop_properties hp).2.2.2.nodup_iff.mp h.2.2.2.2)).2
  refine ⟨?_,?_,?_,?_,hnd⟩
  · intro v hv hn hf
    apply (queue_pop_mem_iff hp h.2.2.2.2).mpr
    refine ⟨h.1 v hv hn hf,?_⟩
    intro he;cases he;exact hstale rfl
  · intro k v hk hd;exact h.2.1 k v ((queue_pop_mem_iff hp h.2.2.2.2).mp hk).1 hd
  · intro k v hk;exact h.2.2.1 k v ((queue_pop_mem_iff hp h.2.2.2.2).mp hk).1
  · intro k v hk;exact h.2.2.2.1 k v ((queue_pop_mem_iff hp h.2.2.2.2).mp hk).1

theorem heap_queue_pop_visit {g:G} {before after:Int→Prop} {values:List Int} {q q':Queue} {u d:Int}
    (h:heap_queue_refines_unvisited_dist g before values q) (hp:index_queue_pop_result q q' u d)
    (hd:d=dist_cell values u) (ha:visited_set_add before u after):heap_queue_refines_unvisited_dist g after values q':=by
  have hnd:=(List.nodup_cons.mp ((queue_pop_properties hp).2.2.2.nodup_iff.mp h.2.2.2.2)).2
  refine ⟨?_,?_,?_,?_,hnd⟩
  · intro v hv hn hf
    apply (queue_pop_mem_iff hp h.2.2.2.2).mpr
    refine ⟨h.1 v hv (fun hh=>hn ((ha v).mpr (Or.inl hh))) hf,?_⟩
    intro he;have hvu:=congrArg Prod.snd he
    exact hn ((ha v).mpr (Or.inr hvu))
  · intro k v hk hkv hav
    obtain ⟨hmem,hne⟩:=(queue_pop_mem_iff hp h.2.2.2.2).mp hk
    rcases (ha v).mp hav with hav|he
    · exact h.2.1 k v hmem hkv hav
    · subst v
      apply hne;apply Prod.ext;exact hkv.trans hd.symm;rfl
  · intro k v hk;exact h.2.2.1 k v ((queue_pop_mem_iff hp h.2.2.2.2).mp hk).1
  · intro k v hk;exact h.2.2.2.1 k v ((queue_pop_mem_iff hp h.2.2.2.2).mp hk).1

theorem heap_queue_push_items_valid {g:G} {q:Queue} {v c:Int}
    (hq:heap_queue_items_valid g q) (hv:vertex_valid g v) (hc:0≤c ∧ c≤infinity):
    heap_queue_items_valid g (multiset_insert q (heap_item c v)):=by
  intro x hx
  rcases List.mem_cons.mp hx with rfl|hx
  · exact ⟨hv,hc⟩
  · exact hq x hx

theorem heap_queue_push_refines {g:G} {n:Int} {vs:Int→Prop} {values:List Int} {q:Queue} {v c:Int}
    (hg:graph_has_size g n) (hs:vector_shape values) (hv:vertex_valid g v) (hn:¬vs v)
    (hvalid:heap_queue_items_valid g q) (h:heap_queue_refines_unvisited_dist g vs values q)
    (hc:c<dist_cell values v) (hb:0≤c ∧ c<infinity):
    heap_queue_refines_unvisited_dist g vs (replace_Znth v c values) (multiset_insert q (heap_item c v)):=by
  have hvb:=graph_has_size_vertex_valid_storage hg hv
  have hsame:=dist_cell_replace_Znth_same (x:=c) hs hvb
  have hdiff:∀w,vertex_valid g w→w≠v→dist_cell (replace_Znth v c values) w=dist_cell values w:=by
    intro w hw hne
    exact dist_cell_replace_Znth_diff hs hvb (graph_has_size_vertex_valid_storage hg hw) hne
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro w hw hn' hf
    by_cases he:w=v
    · subst w;rw [hsame];exact List.mem_cons_self
    · apply List.mem_cons_of_mem
      rw [hdiff w hw he] at hf ⊢
      exact h.1 w hw hn' hf
  · intro k w hk hkw
    rcases List.mem_cons.mp hk with he|hk
    · cases he;exact hn
    · have hw:=(hvalid (k,w) hk).1
      by_cases he:w=v
      · subst w;rw [hsame] at hkw
        have hh:=h.2.2.1 k v hk;omega
      · rw [hdiff w hw he] at hkw;exact h.2.1 k w hk hkw
  · intro k w hk
    rcases List.mem_cons.mp hk with he|hk
    · cases he;rw [hsame]
    · by_cases he:w=v
      · subst w;rw [hsame];have hh:=h.2.2.1 k v hk;omega
      · rw [hdiff w (hvalid (k,w) hk).1 he];exact h.2.2.1 k w hk
  · intro k w hk
    rcases List.mem_cons.mp hk with he|hk
    · cases he;exact hb.2
    · exact h.2.2.2.1 k w hk
  · apply List.nodup_cons.mpr
    exact ⟨fun hh=>by have hle:=h.2.2.1 c v hh;omega,h.2.2.2.2⟩

theorem heap_queue_pop_selected_min {g:G} {n:Int} {vs:Int→Prop} {values:List Int} {q q':Queue} {u d:Int}
    (hg:graph_has_size g n) (hs:dist_values_safe values) (hv:heap_queue_items_valid g q)
    (h:heap_queue_refines_unvisited_dist g vs values q) (hp:index_queue_pop_result q q' u d)
    (hd:d=dist_cell values u):dijkstra_selected_min g vs values u:=by
  classical
  obtain ⟨hmem,hmin,_,_⟩:=queue_pop_properties hp
  have hu:vertex_valid g u:=(hv (d,u) hmem).1
  have hnu:=h.2.1 d u hmem hd
  have hdf:=h.2.2.2.1 d u hmem
  have hdu:cell_as_distance (dist_cell values u)=some d:=by
    rw [←hd];simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg (by omega : d≠infinity)]
  refine ⟨fun hh=>hnu hh.2,?_⟩
  intro v hn
  rw [dijkstra_array_state_dist_valid hu,hdu]
  by_cases hv':vertex_valid g v
  · rw [dijkstra_array_state_dist_valid hv']
    have hnv:¬vs v:=fun hh=>hn ⟨hv',hh⟩
    have hsafe:=hs v (graph_has_size_vertex_valid_storage hg hv')
    by_cases hinf:dist_cell values v=infinity
    · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,hinf,ite_true];exact Z_op_le_none_r _
    · simp only [cell_as_distance,DijkstraGraph.cell_as_distance,if_neg hinf]
      exact hmin (dist_cell values v,v) (h.1 v hv' hnv (by omega))
  · change Z_op_le (some d) (if vertex_valid g v then cell_as_distance (dist_cell values v) else none)
    rw [if_neg hv'];exact Z_op_le_none_r _

end
end DijkstraIndexQueue
