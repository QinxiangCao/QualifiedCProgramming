import SimpleC.EE.LLM_bench.Algorithms.Dijkstra.Dijkstra_linked_forward_star_index_queue_proof_lib
import Mathlib.Data.Int.Interval
namespace DijkstraIndexQueue
open AUXLib DijkstraLinkedForwardStar MonadLib.StateRelMonad
open DijkstraGraph (infinity graph_wf)
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib
noncomputable section
set_option maxHeartbeats 600000

theorem processed_pairs_length_bound {g:G} {pairs:List (Int×Int)}
    (hw:graph_wf g) (hn:pairs.Nodup) (hv:∀p∈pairs,vertex_pair_valid g p):Zlength pairs≤100:=by
  classical
  have hs:pairs.toFinset ⊆ (Finset.Ico (0:Int) 10).product (Finset.Ico (0:Int) 10):=by
    intro p hp
    have hb:=hv p (List.mem_toFinset.mp hp)
    have hn10:=hw.1.2
    change g.vertex_count≤10 at hn10
    change (0≤p.1 ∧ p.1<g.vertex_count) ∧ (0≤p.2 ∧ p.2<g.vertex_count) at hb
    exact Finset.mem_product.mpr ⟨Finset.mem_Ico.mpr ⟨hb.1.1,by omega⟩,Finset.mem_Ico.mpr ⟨hb.2.1,by omega⟩⟩
  have hc:=Finset.card_le_card hs
  rw [List.toFinset_card_of_nodup hn] at hc
  have hi:((Finset.Ico (0:Int) 10).product (Finset.Ico (0:Int) 10)).card=100:=by decide
  rw [hi] at hc
  unfold Zlength; simp only [Int.ofNat_eq_coe];omega

theorem heap_queue_loop_capacity_bound {g:G} {vs:Int→Prop} {q:Queue}
    (hw:graph_wf g) (h:heap_queue_loop_capacity_state g vs q):multiset_size q≤101:=by
  obtain ⟨pairs,hb,_⟩:=h
  have hl:=processed_pairs_length_bound hw hb.1 hb.2.1
  have hc:=hb.2.2;omega

theorem heap_queue_edge_capacity_bound {g:G} {vs:Int→Prop} {u e:Int} {hv tv nv:List Int} {q:Queue}
    (hw:graph_wf g) (h:heap_queue_edge_capacity_state g vs u e hv tv nv q):multiset_size q≤101:=by
  obtain ⟨_,_,pairs,hb,hfrom,_⟩:=h
  exact heap_queue_loop_capacity_bound hw ⟨pairs,hb,hfrom⟩

theorem heap_queue_capacity_singleton {g:G} {src:Int} {vs:Int→Prop}:
    heap_queue_loop_capacity_state g vs (singleton_source_queue src):=by
  refine ⟨[],⟨List.nodup_nil,?_,?_⟩,?_⟩
  · intro p hp;cases hp
  · simp only [singleton_source_queue,multiset_insert,list_to_multiset,multiset_size,multiset.mlist,Zlength,List.length_cons,List.length_nil];decide
  · intro u v hp;cases hp

theorem heap_queue_capacity_pop {g:G} {vs:Int→Prop} {q q':Queue} {u d:Int}
    (hc:heap_queue_loop_capacity_state g vs q) (hp:index_queue_pop_result q q' u d):heap_queue_loop_capacity_state g vs q':=by
  obtain ⟨pairs,hb,hfrom⟩:=hc
  refine ⟨pairs,⟨hb.1,hb.2.1,?_⟩,hfrom⟩
  have hh:=(queue_pop_properties hp).2.2.1
  have hz:=hb.2.2;omega

theorem heap_queue_edge_capacity_start {g:G} {before after:Int→Prop} {q:Queue} {u e:Int} {hv tv nv:List Int}
    (ha:visited_set_add before u after) (hn:¬before u)
    (hchain:e= -1 ∨ next_chain nv (Znth u hv (-1)) e)
    (hc:heap_queue_loop_capacity_state g before q):heap_queue_edge_capacity_state g after u e hv tv nv q:=by
  obtain ⟨pairs,hb,hfrom⟩:=hc
  refine ⟨(ha u).mpr (Or.inr rfl),hchain,pairs,hb,?_,?_⟩
  · intro v w hp;exact (ha v).mpr (Or.inl (hfrom v w hp))
  · intro idx _ hp;exact hn (hfrom u _ hp)

theorem heap_queue_edge_capacity_finish {g:G} {vs:Int→Prop} {q:Queue} {u e:Int} {hv tv nv:List Int}
    (h:heap_queue_edge_capacity_state g vs u e hv tv nv q):heap_queue_loop_capacity_state g vs q:=by
  obtain ⟨_,_,pairs,hb,hfrom,_⟩:=h
  exact ⟨pairs,hb,hfrom⟩

theorem next_chain_zero_tail_to_head {nv:List Int} {e idx:Int} (he:0≤e ∧ e<Zlength nv)
    (h:next_chain nv (Znth e nv 0) idx):next_chain nv e idx:=by
  have hn:Znth e nv 0≠ -1:=by intro hh;rw [hh] at h;exact next_chain_minus_one_false h
  have hsame:Znth e nv 0=Znth e nv (-1):=Znth_indep _ _ _ _ he
  exact .next e idx he (by rwa [←hsame]) (by rwa [←hsame])

theorem heap_queue_edge_capacity_skip {g:G} {m:Int} {vs:Int→Prop} {q:Queue} {u e:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u) (he:edge_index m e)
    (hc:heap_queue_edge_capacity_state g vs u e hv tv nv q):heap_queue_edge_capacity_state g vs u (Znth e nv 0) hv tv nv q:=by
  obtain ⟨hvis,hchain,pairs,hb,hfrom,hfresh⟩:=hc
  have hch:next_chain nv (Znth u hv (-1)) e:=hchain.resolve_left (by have hh:=he.1;omega)
  have hf:=current_edge_facts hm hu hch he
  refine ⟨hvis,hf.next_chain,pairs,hb,hfrom,?_⟩
  intro idx hi hp
  exact hfresh idx (next_chain_zero_tail_to_head hf.next_bounds hi) hp

theorem heap_queue_edge_capacity_push {g:G} {m:Int} {vs:Int→Prop} {q q':Queue} {u e c:Int} {hv tv wv nv:List Int}
    (hm:forward_star_model g m hv tv wv nv) (hu:vertex_valid g u) (he:edge_index m e)
    (hp:index_queue_push_result q q' (Znth e tv 0) c)
    (hc:heap_queue_edge_capacity_state g vs u e hv tv nv q):heap_queue_edge_capacity_state g vs u (Znth e nv 0) hv tv nv q':=by
  obtain ⟨hvis,hchain,pairs,hb,hfrom,hfresh⟩:=hc
  have hch:next_chain nv (Znth u hv (-1)) e:=hchain.resolve_left (by have hh:=he.1;omega)
  have hf:=current_edge_facts hm hu hch he
  have hnew:(u,Znth e tv 0)∉pairs:=hfresh e (.here e hf.next_bounds)
  refine ⟨hvis,hf.next_chain,(u,Znth e tv 0)::pairs,⟨List.nodup_cons.mpr ⟨hnew,hb.1⟩,?_,?_⟩,?_,?_⟩
  · intro p hmem
    rcases List.mem_cons.mp hmem with rfl|hmem
    · exact ⟨hu,hf.target_valid⟩
    · exact hb.2.1 p hmem
  · subst q'
    change Zlength (heap_item c (Znth e tv 0)::mlist q)≤Zlength ((u,Znth e tv 0)::pairs)+1
    simp only [Zlength,List.length_cons,Int.ofNat_eq_coe,Int.natCast_add,Int.natCast_one] at hb ⊢
    have hh:=hb.2.2;change (mlist q).length≤(pairs.length:Int)+1 at hh
    omega
  · intro v w hmem
    rcases List.mem_cons.mp hmem with heq|hmem
    · have hvu:=congrArg Prod.fst heq;change v=u at hvu;exact hvu ▸ hvis
    · exact hfrom v w hmem
  · intro idx hi hmem
    rcases List.mem_cons.mp hmem with heq|hmem
    · have hdone:forward_star_done_edge_set hv tv wv nv u (Znth e nv 0) (u,Znth e tv 0):=
        (hf.done_update (u,Znth e tv 0)).mpr (Or.inr rfl)
      have hneq:Znth e nv 0≠ -1:=by intro hh;rw [hh] at hi;exact next_chain_minus_one_false hi
      have hidx:=next_chain_target_bounds hi
      have hlen:Zlength tv=Zlength nv:=by rw [hm.2.2.2.2.1.1,hm.2.2.2.2.1.2.2.1]
      apply hdone.2
      refine ⟨idx,Znth idx tv 0,Znth idx wv 0,⟨hneq,hi⟩,heq.symm,?_,rfl,rfl⟩
      rwa [hlen]
    · exact hfresh idx (next_chain_zero_tail_to_head hf.next_bounds hi) hmem
end
end DijkstraIndexQueue
