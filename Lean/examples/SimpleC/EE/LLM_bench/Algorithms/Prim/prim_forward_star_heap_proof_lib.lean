import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
import Mathlib.Data.Fintype.Card

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
open SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open SimpleC.EE.LLM_bench.Data_structures.priority_queue_decrease_key.priority_queue_decrease_key_lib
open AUXLib SumLib GraphLib MaxMinLib MonadLib.StateRelMonad
set_option maxHeartbeats 800000

theorem partial_map_add_present_same (M : partial_map) (v k : Int) :
    partial_map_present (partial_map_add M v k) v k := by
  simp only [partial_map_present,partial_map_get,partial_map_add,ite_true]

theorem partial_map_add_present_other {M : partial_map} {v w k q : Int} (h : w ≠ v) :
    partial_map_present (partial_map_add M v k) w q ↔ partial_map_present M w q := by
  simp only [partial_map_present,partial_map_get,partial_map_add,if_neg h]

theorem partial_map_add_present_inv {M : partial_map} {v w k q : Int}
    (h : partial_map_present (partial_map_add M v k) w q) :
    (w=v ∧ q=k) ∨ (w≠v ∧ partial_map_present M w q) := by
  by_cases hw : w=v
  · subst w
    simp only [partial_map_present,partial_map_get,partial_map_add,ite_true,Option.some.injEq] at h
    exact Or.inl ⟨rfl,h.symm⟩
  · exact Or.inr ⟨hw,(partial_map_add_present_other hw).mp h⟩

theorem partial_map_remove_present_iff {M : partial_map} {v w k : Int} :
    partial_map_present (partial_map_remove M v) w k ↔ w≠v ∧ partial_map_present M w k := by
  by_cases h : w=v
  · subst w
    simp [partial_map_present,partial_map_get,partial_map_remove]
  · simp [partial_map_present,partial_map_get,partial_map_remove,h]

theorem partial_map_minimum_add_empty_inv {v k : Int} {item : Int × Int}
    (h : partial_map_minimum (partial_map_add partial_map_empty v k) item) :
    item_data item = v ∧ item_key item = k := by
  rcases partial_map_add_present_inv h.1 with h | ⟨_,h⟩
  · exact h
  · cases h

theorem partial_map_minimum_to_min_vertex_in_lowcost_range {g : G} {s : St}
    {lc ep : List Int} {inf key vertex : Int} {M : partial_map}
    (hl : lowcost_parent_match g s lc ep inf) (hm : prim_heap_map_matches_state g s lc ep inf M)
    (hmin : partial_map_minimum M (heap_item key vertex)) :
    min_vertex_in_range g s (Zlength lc) inf vertex lc ep := by
  obtain ⟨hv,hkey⟩ := hm.1 vertex key hmin.1
  have hr := (In_Zrange 0 (Zlength lc) vertex).mp (hl.1 vertex hv.1).1
  refine Or.inr ⟨hv,hr,⟨hr,hv⟩,?_⟩
  intro v h
  have hle := hmin.2 v (Znth v lc 0) (hm.2 v h.2)
  change key ≤ Znth v lc 0 at hle
  change Znth vertex lc 0 ≤ Znth v lc 0
  rwa [← hkey]

theorem heap_pos_consistent_empty (n : Int) (hn : 0 ≤ n) :
    heap_pos_consistent [] (repeat_Z absent n) n 0 := by
  refine ⟨hn,?_,?_,?_,?_⟩
  · simp only [repeat_Z,Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hn]
  · intro i hi; omega
  · intro i hi; omega
  · intro v hv
    left
    exact Znth_repeat_lt absent n.toNat v absent (by
      simpa only [Int.ofNat_eq_coe,Int.toNat_of_nonneg hn] using hv)

theorem heap_representation_empty (n : Int) (hn : 0 ≤ n) :
    heap_representation partial_map_empty [] [] (repeat_Z absent n) n 0 := by
  refine ⟨by omega,by decide,⟨rfl,rfl,?_,?_,?_⟩,?_,heap_pos_consistent_empty n hn⟩
  · intro i j hi; omega
  · intro i hi; omega
  · intro v k h; cases h
  · intro c hc; omega

theorem scan_directed_edges_partial_map_update_to_scan {g : G} {s : St} {t w ds lc ep lc' ep' : List Int}
    {M M' : partial_map} (h : scan_directed_edges_partial_map_update g s t w ds lc ep M lc' ep' M') :
    scan_directed_edges_update g s t w ds lc ep lc' ep' := by
  induction h with
  | nil lc ep M => exact .nil lc ep
  | cons de rest lc0 ep0 lc1 ep1 lc2 ep2 M0 M1 M2 hstep _ _ ih =>
      exact .cons de rest lc0 ep0 lc1 ep1 lc2 ep2 hstep ih

theorem scan_directed_edges_partial_map_update_app {g : G} {s : St} {t w ds ds' lc ep lc' ep' lc'' ep'' : List Int}
    {M M' M'' : partial_map}
    (h : scan_directed_edges_partial_map_update g s t w ds lc ep M lc' ep' M')
    (h' : scan_directed_edges_partial_map_update g s t w ds' lc' ep' M' lc'' ep'' M'') :
    scan_directed_edges_partial_map_update g s t w (ds++ds') lc ep M lc'' ep'' M'' := by
  induction h with
  | nil => exact h'
  | cons de rest lc0 ep0 lc1 ep1 lc2 ep2 M0 M1 M2 hstep hmap _ ih =>
      exact .cons de (rest++ds') lc0 ep0 lc1 ep1 lc'' ep'' M0 M1 M'' hstep hmap (ih h')

theorem candidate_vertex_lowcost_int_range {n m v : Int} {f t w lc ep : List Int} {g : G} {s : St}
    (hg : array_graph n m f t w g)
    (hw : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e w 0 ∧ Znth e w 0 < 1000000000)
    (hv : candidate_vertex g s lc ep 1000000000 v) :
    SimpleC.SL.IntLib.INT_MIN ≤ Znth v lc 0 ∧ Znth v lc 0 ≤ SimpleC.SL.IntLib.INT_MAX := by
  have hb := directed_edge_div2_bound hv.2.2.2.1
  rw [array_graph_edge_count hg] at hb
  have he := (hg.2.2.2.2.2.2.2 _ ((In_Zrange 0 m _).mp hb)).2.2
  have heq := hv.2.2.2.2.2.2
  change some (g.graph_weight (Znth v ep 0 / 2)) = some (Znth v lc 0) at heq
  have heq := Option.some.inj heq
  have hr := hw _ hb
  rw [he] at heq
  rw [← heq]
  change -2147483648 ≤ Znth (Znth v ep 0 / 2) w 0 ∧ Znth (Znth v ep 0 / 2) w 0 ≤ 2147483647
  omega

theorem prim_heap_loop_pop_after {n m src chosen key vertex : Int} {f t w lc visited ep : List Int}
    {g : G} {s : St} {M : partial_map} {X : Unit → St → Prop}
    (hg : array_graph n m f t w g)
    (hw : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e w 0 ∧ Znth e w 0 < 1000000000)
    (hs : src ∈ g.graph_vertices) (hc : 0 ≤ chosen ∧ chosen < n)
    (hl : prim_heap_loop_state g src chosen s lc visited ep M X)
    (hm : partial_map_minimum M (heap_item key vertex)) :
    prim_queue_map_pop M (partial_map_remove M vertex) vertex key ∧
    prim_heap_after_pop_state g src chosen s lc visited ep M (partial_map_remove M vertex) vertex key X ∧
    (0 ≤ vertex ∧ vertex < n) ∧
    (SimpleC.SL.IntLib.INT_MIN ≤ key ∧ key ≤ SimpleC.SL.IntLib.INT_MAX) := by
  have hp : prim_queue_map_pop M (partial_map_remove M vertex) vertex key := ⟨hm,rfl⟩
  rcases hl with h | h
  · have hi := partial_map_minimum_add_empty_inv (h.2.2.2.2.2.1 ▸ hm)
    change vertex=src ∧ key=0 at hi
    obtain ⟨rfl,rfl⟩ := hi
    exact ⟨hp,⟨Or.inl h,hp,Or.inl ⟨h.1,rfl,rfl,h.2.1⟩⟩,array_graph_vertex_range hg hs,by decide⟩
  · have hm' := h.2.2.2.2.2.2.1
    have hv := hm'.1 vertex key hm.1
    have hmin := partial_map_minimum_to_min_vertex_in_lowcost_range h.2.2.2.2.2.1 hm' hm
    refine ⟨hp,⟨Or.inr h,hp,Or.inr ⟨h.1,hm,hm',hv.2,hmin⟩⟩,array_graph_vertex_range hg hv.1.1,?_⟩
    rw [hv.2]
    exact candidate_vertex_lowcost_int_range hg hw hv.1

theorem candidate_vertex_by_iff {g : G} {s : St} {f t : V → E → Prop} {lc ep : List Int}
    {inf v : Int} (he : ¬ vvalid s.graph_in_state v → ∀ e, f v e ↔ t v e) :
    candidate_vertex_by g s f lc ep inf v ↔ candidate_vertex_by g s t lc ep inf v := by
  unfold candidate_vertex_by min_object_of_subset
  constructor <;> intro h
  · refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_,h.2.2.2.2.2.2⟩
    exact ⟨(he h.2.1 _).mp h.2.2.2.2.2.1.1,fun e ht => h.2.2.2.2.2.1.2 e ((he h.2.1 e).mpr ht)⟩
  · refine ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1,?_,h.2.2.2.2.2.2⟩
    exact ⟨(he h.2.1 _).mpr h.2.2.2.2.2.1.1,fun e ht => h.2.2.2.2.2.1.2 e ((he h.2.1 e).mp ht)⟩

theorem prim_heap_map_matches_state_by_iff {g : G} {s : St} {f t : V → E → Prop}
    {lc ep : List Int} {inf : Int} {M : partial_map}
    (hm : prim_heap_map_matches_state_by g s f lc ep inf M)
    (he : ∀ v e, ¬ vvalid s.graph_in_state v → (f v e ↔ t v e)) :
    prim_heap_map_matches_state_by g s t lc ep inf M := by
  constructor
  · intro v k hk
    have h := hm.1 v k hk
    exact ⟨(candidate_vertex_by_iff (fun hv e => he v e hv)).mp h.1,h.2⟩
  · intro v hv
    exact hm.2 v ((candidate_vertex_by_iff (fun hv e => he v e hv)).mpr hv)

theorem candidate_vertex_by_iff_lowcost {g : G} {s : St} {edges : V → E → Prop}
    {lc ep : List Int} {inf v : Int}
    (hl : lowcost_parent_match_by g (fun v => ¬ vvalid s.graph_in_state v) edges lc ep inf) :
    candidate_vertex_by g s edges lc ep inf v ↔
      v ∈ g.graph_vertices ∧ ¬ vvalid s.graph_in_state v ∧ Znth v lc 0 < inf := by
  constructor
  · intro h; exact ⟨h.1,h.2.1,h.2.2.2.2.1⟩
  · rintro ⟨hv,hn,hlt⟩
    rcases hl.2 v hv hn with ⟨de,he,hd,hb,hw,hm,hwe⟩ | hempty
    · exact ⟨hv,hn,he ▸ hd,he ▸ hb,hw,he ▸ hm,he ▸ hwe⟩
    · have he := hempty.2.2; omega

theorem prim_heap_map_matches_state_by_one_directed_edge {g : G} {s : St} {edges : V → E → Prop}
    {t w lc ep lc' ep' : List Int} {de inf : Int} {M M' : partial_map}
    (hl : lowcost_parent_match_by g (fun v => ¬ vvalid s.graph_in_state v) edges lc ep inf)
    (hm : prim_heap_map_matches_state_by g s edges lc ep inf M)
    (hs : scan_one_directed_edge_update g s t w lc ep de lc' ep')
    (hmap : partial_map_update_one_directed_edge g s t w lc de M M')
    (ht : Znth de t 0 ∈ g.graph_vertices) (hb : 0 ≤ de ∧ de < 2*graph_edge_count g)
    (hw : Znth de w 0 < inf) (hweight : weight g (de/2) = some (Znth de w 0)) :
    prim_heap_map_matches_state_by g s (add_scanned_edge_for_vertex g s t edges de) lc' ep' inf M' := by
  have hl' := scan_one_directed_edge_update_lowcost_parent_match_by hl hs ht hb hw hweight
  have hc (v : Int) := candidate_vertex_by_iff_lowcost (v := v) hl
  have hc' (v : Int) := candidate_vertex_by_iff_lowcost (v := v) hl'
  rcases hs with ⟨hcut,hlt,rfl,rfl⟩ | ⟨hno,rfl,rfl⟩
  · have heq : M' = partial_map_update_or_add M (Znth de t 0) (Znth de w 0) := by
      rcases hmap with ⟨_,_,h⟩ | ⟨h,_⟩
      · exact h
      · rcases h with h | h
        · exact (h hcut).elim
        · omega
    subst M'
    have hz := (hl.1 _ ht).1
    have hsame : Znth (Znth de t 0) (replace_Znth (Znth de t 0) (Znth de w 0) lc) 0 = Znth de w 0 :=
      Znth_replace_Znth_Same 0 lc _ _ hz
    have hdiff (v : Int) (hv : v ∈ g.graph_vertices) (hne : v ≠ Znth de t 0) :
        Znth v (replace_Znth (Znth de t 0) (Znth de w 0) lc) 0 = Znth v lc 0 := by
      exact Znth_replace_Znth_diff_nonneg lc _ v _ hz.1 (hl.1 v hv).1.1 (Ne.symm hne)
    constructor
    · intro v k hk
      rcases partial_map_add_present_inv hk with ⟨rfl,rfl⟩ | ⟨hne,hold⟩
      · exact ⟨(hc' _).mpr ⟨ht,hcut.1,by rw [hsame]; exact hw⟩,hsame.symm⟩
      · obtain ⟨hv,hkey⟩ := hm.1 v k hold
        have hv := (hc _).mp hv
        exact ⟨(hc' _).mpr ⟨hv.1,hv.2.1,(hdiff v hv.1 hne).symm ▸ hv.2.2⟩,hkey.trans (hdiff v hv.1 hne).symm⟩
    · intro v hv
      by_cases hve : v=Znth de t 0
      · subst v
        rw [hsame]
        exact partial_map_add_present_same _ _ _
      · have hv' := (hc' v).mp hv
        apply (partial_map_add_present_other hve).mpr
        rw [hdiff v hv'.1 hve]
        apply hm.2 v
        apply (hc _).mpr
        have hv := (hc' _).mp hv
        exact ⟨hv.1,hv.2.1,(hdiff v hv.1 hve) ▸ hv.2.2⟩
  · have heq : M'=M := by
      rcases hmap with ⟨hcut,hlt,_⟩ | ⟨_,h⟩
      · rcases hno with h | h
        · exact (h hcut).elim
        · omega
      · exact h
    subst M'
    exact ⟨fun v k hk => let h := hm.1 v k hk; ⟨(hc' _).mpr ((hc _).mp h.1),h.2⟩,
      fun v hv => hm.2 v ((hc _).mpr ((hc' _).mp hv))⟩

theorem prim_heap_map_after_pop_by_selected_add {g : G} {s sn : St} {fn tn lc ep : List Int}
    {idx cost : Int} {M M' : partial_map}
    (hm : prim_heap_map_matches_state g s lc ep 1000000000 M)
    (hp : prim_queue_map_pop M M' idx cost)
    (ha : selected_parent_add_to_mst g s sn fn tn ep idx) :
    prim_heap_map_matches_state_by g sn (is_cut_edge_to_vertex g s) lc ep 1000000000 M' := by
  rw [hp.2]
  constructor
  · intro v k hv
    obtain ⟨hne,hv⟩ := partial_map_remove_present_iff.mp hv
    obtain ⟨hc,hk⟩ := hm.1 v k hv
    refine ⟨⟨hc.1,?_,hc.2.2⟩,hk⟩
    intro hvs
    rcases (selected_parent_add_to_mst_vvalid ha).mp hvs with hvs | he
    · exact hc.2.1 hvs
    · exact hne he
  · intro v hv
    apply partial_map_remove_present_iff.mpr
    refine ⟨?_,hm.2 v ⟨hv.1,?_,hv.2.2⟩⟩
    · intro he
      exact hv.2.1 ((selected_parent_add_to_mst_vvalid ha).mpr (Or.inr he))
    · intro hvs
      exact hv.2.1 ((selected_parent_add_to_mst_vvalid ha).mpr (Or.inl hvs))

theorem scan_minIndex_adjacency_map_prefix_start {g : G} {s : St}
    {fn first link tn wn lc ep : List Int} {idx : Int} {M : partial_map} {base : V → E → Prop}
    (hf : first_link_matches_vertex_directed_edges g fn first link) (hi : idx ∈ g.graph_vertices)
    (hl : lowcost_parent_match_by g (fun v => ¬ vvalid s.graph_in_state v) base lc ep 1000000000)
    (hm : prim_heap_map_matches_state_by g s base lc ep 1000000000 M)
    (he : ∀ v e, ¬ vvalid s.graph_in_state v →
      (add_vertex_directed_edges_for_vertex g s fn tn idx base v e ↔ is_cut_edge_to_vertex g s v e)) :
    scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx (Znth idx first 0) lc ep M lc ep M := by
  obtain ⟨chain,hchain,hperm⟩ := hf idx hi
  exact ⟨base,[],chain,hchain,hchain,hperm,.nil lc ep M,hl,hm,he⟩

theorem scan_minIndex_adjacency_map_prefix_to_scan {g : G} {s : St}
    {fn first link tn wn lc ep lc' ep' : List Int} {idx current : Int} {M M' : partial_map}
    (h : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx current lc ep M lc' ep' M') :
    scan_minIndex_adjacency_prefix_update g s fn first link tn wn idx current lc ep lc' ep' := by
  obtain ⟨base,ds,rest,hfirst,hlink,hperm,hscan,_⟩ := h
  exact ⟨ds,rest,hfirst,hlink,hperm,scan_directed_edges_partial_map_update_to_scan hscan⟩

theorem add_scanned_edges_for_vertex_snoc (g : G) (s : St) (t : List Int)
    (base : V → E → Prop) (ds : List DE) (de : DE) :
    add_scanned_edges_for_vertex g s t base (ds++[de]) =
    add_scanned_edge_for_vertex g s t (add_scanned_edges_for_vertex g s t base ds) de := by
  induction ds generalizing base with
  | nil => rfl
  | cons a ds ih => exact ih _

theorem scan_minIndex_adjacency_map_prefix_step {g : G} {s : St}
    {fn first link tn wn lc ep lc' ep' lc'' ep'' : List Int} {idx current : Int} {M M' M'' : partial_map}
    (he : current ≠ -1)
    (h : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx current lc ep M lc' ep' M')
    (hs : scan_one_directed_edge_update g s tn wn lc' ep' current lc'' ep'')
    (hm : partial_map_update_one_directed_edge g s tn wn lc' current M' M'')
    (ht : Znth current tn 0 ∈ g.graph_vertices)
    (hb : 0 ≤ current ∧ current < 2*graph_edge_count g)
    (hw : Znth current wn 0 < 1000000000)
    (hweight : weight g (current/2) = some (Znth current wn 0)) :
    scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx (Znth current link 0)
      lc ep M lc'' ep'' M'' := by
  obtain ⟨base,ds,rest,hfirst,hlink,hperm,hscan,hl,hmap,hcut⟩ := h
  cases hlink with
  | nil => exact (he rfl).elim
  | cons de rest hne htail =>
    refine ⟨base,ds++[current],rest,?_,htail,?_,?_,?_,?_,hcut⟩
    · simpa only [List.append_assoc,List.singleton_append] using hfirst
    · simpa only [List.append_assoc,List.singleton_append] using hperm
    · exact scan_directed_edges_partial_map_update_app hscan
        (.cons current [] lc' ep' lc'' ep'' lc'' ep'' M' M'' M'' hs hm (.nil lc'' ep'' M''))
    · rw [add_scanned_edges_for_vertex_snoc]
      exact scan_one_directed_edge_update_lowcost_parent_match_by hl hs ht hb hw hweight
    · rw [add_scanned_edges_for_vertex_snoc]
      exact prim_heap_map_matches_state_by_one_directed_edge hl hmap hs hm ht hb hw hweight

theorem scan_minIndex_adjacency_map_prefix_finish {g : G} {s : St}
    {fn first link tn wn lc ep lc' ep' : List Int} {idx : Int} {M M' : partial_map}
    (h : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx (-1) lc ep M lc' ep' M') :
    scan_minIndex_adjacency_map_update g s fn first link tn wn idx lc ep M lc' ep' M' ∧
    lowcost_parent_match g s lc' ep' 1000000000 := by
  have hscan := scan_minIndex_adjacency_prefix_finish (scan_minIndex_adjacency_map_prefix_to_scan h)
  obtain ⟨base,ds,rest,hfirst,hlink,hperm,hsc,hl,hm,hcut⟩ := h
  have hr := is_link_chain_minus1_inv hlink
  subst rest
  simp only [List.append_nil] at hperm
  have he (v e : Int) (hv : ¬ vvalid s.graph_in_state v) :
      add_scanned_edges_for_vertex g s tn base ds v e ↔ is_cut_edge_to_vertex g s v e := by
    rw [add_scanned_edges_for_vertex_spec]
    apply Iff.trans ?_ (hcut v e hv)
    unfold add_vertex_directed_edges_for_vertex
    simp only [hperm.mem_iff]
  have hm' := prim_heap_map_matches_state_by_iff hm he
  have hl' := lowcost_parent_match_by_iff hl (fun _ _ hv => hv) (fun v e _ hv => he v e hv)
  exact ⟨⟨hscan,hm'⟩,hl'⟩

theorem prim_heap_after_pop_scan_start {n m src chosen idx cost : Int}
    {f t w fn tn wn first link lc visited ep : List Int} {g : G} {s : St}
    {M M' : partial_map} {X : Unit → St → Prop}
    (hg : array_graph n m f t w g) (henv : PrimEnv g src)
    (hd : directed_array_graph g fn tn wn)
    (hf : first_link_matches_vertex_directed_edges g fn first link)
    (hlc : Zlength lc=n) (hvis : Zlength visited=n) (hep : Zlength ep=n)
    (hi : 0 ≤ chosen ∧ chosen < n) (hidx : 0 ≤ idx ∧ idx < n)
    (h : prim_heap_after_pop_state g src chosen s lc visited ep M M' idx cost X) :
    ∃ sn, prim_heap_scan_state g src (chosen+1) s sn fn first link tn wn
      lc (replace_Znth idx 1 visited) ep lc ep (Znth idx first 0) idx cost M' lc ep M' X := by
  obtain ⟨hloop,hpop,hcase⟩ := h
  rcases hloop with hboot | hrun
  · obtain ⟨rfl,rfl,hcl,hvl,hel,rfl,hsafe⟩ := hboot
    have hmin := partial_map_minimum_add_empty_inv hpop.1
    change idx=src ∧ cost=0 at hmin
    obtain ⟨hidxeq,hcosteq⟩ := hmin
    subst idx cost
    rw [hlc] at hcl
    rw [hvis] at hvl
    rw [hep] at hel
    subst lc visited ep
    have he : M'=partial_map_empty := by
      rw [hpop.2]
      funext v
      simp [partial_map_remove,partial_map_add,partial_map_empty]
    subst M'
    have hmap : prim_heap_map_matches_state_by g (initSt g src) (fun _ _ => False)
        (replace_Znth src 0 (AUXLib.«repeat» 1000000000 n.toNat))
        (AUXLib.«repeat» (-1) n.toNat) 1000000000 partial_map_empty := by
      constructor
      · intro v k h; cases h
      · intro v h
        exact (h.2.2.2.2.2.1.1).elim
    have hprefix := scan_minIndex_adjacency_map_prefix_start (wn := wn) hf henv.prim_src_valid
      (init_lowcost_parent_match_by_empty hg henv.prim_src_valid) hmap
      (fun _ _ _ => initSt_cut_edges_match hg hd)
    refine ⟨initSt g src,by norm_num only; exact ⟨by omega,initSt_growing_subgraph_state henv,
      init_visited_matches hg henv.prim_src_valid,initSt_state_vertex_count g src,
      initSt_parent_edges_match_state g src _,hprefix,rfl,rfl,hsafe⟩⟩
  · obtain ⟨hchosen,hgrow,hvisit,hcount,hparent,hlow,hmap,hsafe⟩ := hrun
    have hc := (hmap.1 idx cost hpop.1.1).1
    have hmin := partial_map_minimum_to_min_vertex_in_lowcost_range hlow hmap hpop.1
    rw [hlc] at hmin
    have hcut := min_vertex_parent_is_min_cut_edge hg hlow hmin (by omega)
    obtain ⟨u,hpair⟩ := is_cut_edge_to_vertex_pair (f := fn) (t := tn) hc.2.2.2.2.2.1.1
    obtain ⟨sn,hadd⟩ := selected_parent_add_to_mst_exists henv.prim_graph_valid hgrow hpair
    have hlow' : lowcost_parent_match_by g (fun v => ¬ vvalid sn.graph_in_state v)
        (is_cut_edge_to_vertex g s) lc ep 1000000000 := by
      apply lowcost_parent_match_by_iff hlow
      · intro v _ hv hs
        exact hv ((selected_parent_add_to_mst_vvalid hadd).mpr (Or.inl hs))
      · intros; rfl
    have hmap' := prim_heap_map_after_pop_by_selected_add hmap hpop hadd
    have hprefix := scan_minIndex_adjacency_map_prefix_start (wn := wn) hf hc.1 hlow' hmap'
      (fun _ _ hv => selected_parent_add_to_mst_cut_edges_match hg hd hadd hv)
    have hv := selected_parent_add_to_mst_visited_matches hadd hvisit (by rwa [hvis])
      (fun v hv => by rw [hvis]; exact array_graph_vertex_range hg hv)
    have hcount' := selected_parent_add_to_mst_state_vertex_count hgrow hadd
    rw [hcount] at hcount'
    have hs := selected_parent_prim2_loop_step henv.prim_graph_valid hg hchosen hi.2 hsafe hcut hadd
    refine ⟨sn,by exact ⟨by omega,selected_parent_add_to_mst_growing hgrow hadd,hv,hcount',
      selected_parent_add_to_mst_parent_edges_match hparent hc.1 hc.2.2.2.1 hadd,
      hprefix,rfl,rfl,by simpa only [Int.add_sub_cancel] using hs⟩⟩

theorem scan_directed_edges_parent_edges {n m src : Int} {f t w tn wn ds lc ep lc' ep' : List Int}
    {g : G} {s : St} (hg : array_graph n m f t w g)
    (hp : parent_edges_match_state g src s ep)
    (hs : scan_directed_edges_update g s tn wn ds lc ep lc' ep')
    (ht : ∀ de, de ∈ ds → 0 ≤ Znth de tn 0) : parent_edges_match_state g src s ep' := by
  induction hs with
  | nil => exact hp
  | cons de rest lc0 ep0 lc1 ep1 lc2 ep2 hone hrest ih =>
    exact ih (scan_one_parent_edges_match_state hg (ht _ List.mem_cons_self) hp hone)
      (fun de hd => ht de (List.mem_cons_of_mem _ hd))

theorem scan_map_prefix_parent_edges {n m src idx current : Int}
    {f t w fn first link tn wn lc ep lc' ep' : List Int} {g : G} {s : St} {M M' : partial_map}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hf : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hp : parent_edges_match_state g src s ep)
    (hs : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx current lc ep M lc' ep' M') :
    parent_edges_match_state g src s ep' := by
  obtain ⟨base,ds,rest,hfirst,hlink,hperm,hscan,_⟩ := hs
  apply scan_directed_edges_parent_edges hg hp (scan_directed_edges_partial_map_update_to_scan hscan)
  intro de hde
  have hb := ((vertex_directed_edges_In g fn idx de).mp (hperm.mem_iff.mp (List.mem_append_left _ hde))).1
  rw [array_graph_edge_count hg] at hb
  exact (directed_array_graph_to_range hg hd hf ht hb).1

theorem prim_heap_scan_state_finish_loop {n m src chosen idx cost : Int}
    {f t w fn first link tn wn lc ep lc' ep' visited : List Int} {g : G} {s sn : St} {M M' : partial_map}
    {X : Unit → St → Prop} (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hf : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hs : prim_heap_scan_state g src chosen s sn fn first link tn wn lc visited ep lc' ep'
      (-1) idx cost M lc' ep' M' X) : prim_heap_loop_state g src chosen sn lc' visited ep' M' X := by
  obtain ⟨hi,hg',hv,hc,hp,hs,_,_,hsafe⟩ := hs
  have hfini := scan_minIndex_adjacency_map_prefix_finish hs
  exact Or.inr ⟨hi,hg',hv,hc,scan_map_prefix_parent_edges hg hd hf ht hp hs,hfini.2,hfini.1.2,hsafe⟩

theorem prim_heap_loop_state_present_if_unfinished {n m src chosen : Int}
    {f t w lc visited ep : List Int} {g : G} {s : St} {M : partial_map} {X : Unit → St → Prop}
    (hg : array_graph n m f t w g) (he : PrimEnv g src) (hi : chosen<n)
    (h : prim_heap_loop_state g src chosen s lc visited ep M X) : ∃ v k, partial_map_present M v k := by
  rcases h with h | ⟨hchosen,hgrow,hvisit,hcount,hparent,hlow,hmap,_⟩
  · rw [h.2.2.2.2.2.1]
    exact ⟨src,0,partial_map_add_present_same _ _ _⟩
  · obtain ⟨v,_,hc⟩ := unfinished_connected_state_has_candidate_vertex_by_count hg he.prim_connected hgrow
      ⟨src,hparent.1⟩ (by omega) hlow
    exact ⟨v,Znth v lc 0,hmap.2 v hc⟩

theorem prim_heap_loop_state_done {n m src : Int} {f t w lc visited ep : List Int}
    {g : G} {s : St} {M : partial_map} {X : Unit → St → Prop}
    (hg : array_graph n m f t w g) (he : gvalid g) (hn : 1≤n) (hl : Zlength lc=n)
    (h : prim_heap_loop_state g src n s lc visited ep M X) : prim_heap_done_state g src s lc visited ep M X := by
  rcases h with h | ⟨_,hg',hv,hc,hp,hlow,hm,hsafe⟩
  · have hz := h.1; omega
  · exact ⟨hg',hv,hc.trans hl.symm,hp,hlow,hm,Prim2_loop_finish he hg (le_refl n) (le_refl n) hsafe⟩

theorem heap_representation_size_le_data_bound {M : partial_map} {keys vals pos : List Int} {n size : Int}
    (h : heap_representation M keys vals pos n size) : size ≤ n := by
  have hn := h.2.2.2.2.1
  have hsize := h.1
  have hvalid := h.2.2.2.2.2.2.1
  have huniq := h.2.2.1.2.2.1
  have hr (i : Fin size.toNat) : (0 : Int) ≤ i.val ∧ (i.val : Int) < size := by
    have hi := i.isLt
    omega
  let f (i : Fin size.toNat) : Fin n.toNat :=
    ⟨(Znth (i.val : Int) vals 0).toNat,by have hv := hvalid i.val (hr i); omega⟩
  have hinj : Function.Injective f := by
    intro i j he
    have heq := congrArg Fin.val he
    change (Znth (i.val : Int) vals 0).toNat = (Znth (j.val : Int) vals 0).toNat at heq
    have hiv := hvalid i.val (hr i)
    have hjv := hvalid j.val (hr j)
    have hz : Znth (i.val : Int) vals 0 = Znth (j.val : Int) vals 0 := by omega
    have hi := huniq i.val j.val (hr i) (hr j) hz
    apply Fin.ext
    omega
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hc
  omega

theorem heap_representation_present_size_positive {M : partial_map} {keys vals pos : List Int} {n size v k : Int}
    (h : heap_representation M keys vals pos n size) (hp : partial_map_present M v k) : 0 < size := by
  obtain ⟨i,hi,_⟩ := h.2.2.1.2.2.2.2 v k hp
  omega

theorem connected_array_graph_vertex_count_le_twice_edges {n m : Int} {f t w : List Int} {g : G}
    (hg : array_graph n m f t w g) (hc : connected g) (hn : 2 ≤ n) : n ≤ 2*m := by
  let endpoints := g.graph_edges.flatMap (fun e => [edge_src g e,edge_dst g e])
  have hstep {e x y : Int} (h : graph_step g e x y) : x ∈ endpoints := by
    apply List.mem_flatMap.mpr
    refine ⟨e,h.1,?_⟩
    rcases h.2.2 with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ List.mem_cons_self
  have hfirst {x y : Int} (hr : reachable g x y) (hne : x≠y) : x∈endpoints := by
    obtain ⟨k,hk⟩ := hr
    cases k with
    | zero => exact (hne hk).elim
    | succ k =>
      obtain ⟨z,⟨e,he⟩,_⟩ := hk
      exact hstep he
  have hsub : g.graph_vertices ⊆ endpoints := by
    intro v hv
    change Int at v
    by_cases hz : v=0
    · have hz' : v = (0 : Int) := hz
      exact hfirst (hc v 1 hv (array_graph_vertex_in hg (show (0 : Int) ≤ 1 ∧ 1 < n by omega)))
        (show v ≠ (1 : Int) by omega)
    · exact hfirst (hc v 0 hv (array_graph_vertex_in hg (show (0 : Int) ≤ 0 ∧ 0 < n by omega))) hz
  have hnodup : g.graph_vertices.Nodup := by rw [hg.1]; exact NoDup_Zrange _ _
  obtain ⟨l,hperm,hsublist⟩ := List.subperm_of_subset hnodup hsub
  have hlen' := hsublist.length_le
  rw [hperm.length_eq] at hlen'
  have helen : endpoints.length = 2*g.graph_edges.length := by
    dsimp only [endpoints]
    induction g.graph_edges with
    | nil => rfl
    | cons e es ih => simp only [List.flatMap_cons,List.length_append,List.length_cons,List.length_nil,ih]; omega
  have hv := array_graph_vertex_count hg
  have he := array_graph_edge_count hg
  change (g.graph_vertices.length : Int)=n at hv
  change (g.graph_edges.length : Int)=m at he
  omega

theorem scan_map_prefix_update_or_add_pre {g : G} {s : St}
    {fn first link tn wn lc ep lc' ep' : List Int} {idx current v k : Int} {M M' : partial_map}
    (h : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx current lc ep M lc' ep' M')
    (hlt : k < Znth v lc' 0) : partial_map_update_or_add_pre M' v k := by
  obtain ⟨base,ds,rest,_,_,_,_,_,hm,_⟩ := h
  cases he : M' v with
  | none => exact Or.inl he
  | some old =>
    have hp : partial_map_present M' v old := he
    have heq := (hm.1 v old hp).2
    exact Or.inr ⟨old,hp,by omega⟩

theorem scan_map_prefix_cut_of_unvisited {n m idx de : Int}
    {f t w fn tn wn first link lc ep lc' ep' visited : List Int} {g : G} {s : St} {M M' : partial_map}
    (hg : array_graph n m f t w g) (hvalid : gvalid g) (hd : directed_array_graph g fn tn wn)
    (hv : visited_matches_state g s visited) (hidx : vvalid s.graph_in_state idx)
    (hs : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx de lc ep M lc' ep' M')
    (hne : de ≠ -1) (hz : Znth (Znth de tn 0) visited 0 = 0) :
    is_cut_edge_to_vertex g s (Znth de tn 0) (de/2) := by
  have hm := (vertex_directed_edges_In g fn idx de).mp
    (scan_minIndex_adjacency_prefix_current_in hne (scan_minIndex_adjacency_map_prefix_to_scan hs))
  have he := array_graph_directed_edge_valid hg (by simpa only [array_graph_edge_count hg] using hm.1)
  have hstep := directed_array_graph_step hd hvalid hm.1 he
  have htarget := step_vvalid2 g _ _ _ hstep
  apply (is_cut_edge_to_vertex_iff g s _ _).mpr
  refine ⟨fun hin => ((hv _ htarget).mpr hin) hz,idx,hidx,?_⟩
  rwa [hm.2] at hstep

theorem prim_heap_scan_state_step {n m src chosen idx de cost : Int}
    {f t w fn first link tn wn lc ep lc' ep' lc'' ep'' visited : List Int} {g : G} {s sn : St}
    {M M' M'' : partial_map} {X : Unit → St → Prop}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hf : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hw : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e w 0 ∧ Znth e w 0 < 1000000000)
    (he : de≠-1)
    (h : prim_heap_scan_state g src chosen s sn fn first link tn wn lc visited ep lc' ep'
      de idx cost M lc' ep' M' X)
    (hs : scan_one_directed_edge_update g sn tn wn lc' ep' de lc'' ep'')
    (hm : partial_map_update_one_directed_edge g sn tn wn lc' de M' M'') :
    prim_heap_scan_state g src chosen s sn fn first link tn wn lc visited ep lc'' ep''
      (Znth de link 0) idx cost M lc'' ep'' M'' X := by
  obtain ⟨hi,hgrow,hvis,hcount,hparent,hprefix,_,_,hsafe⟩ := h
  have hb := ((vertex_directed_edges_In g fn idx de).mp
    (scan_minIndex_adjacency_prefix_current_in he (scan_minIndex_adjacency_map_prefix_to_scan hprefix))).1
  have hb' : 0 ≤ de ∧ de < 2*m := by simpa only [array_graph_edge_count hg] using hb
  have htr := directed_array_graph_to_range hg hd hf ht hb'
  have hwr := directed_array_graph_weight_range hg hd hw hb'
  exact ⟨hi,hgrow,hvis,hcount,hparent,
    scan_minIndex_adjacency_map_prefix_step he hprefix hs hm (array_graph_vertex_in hg htr) hb hwr.2
      (directed_array_graph_weight hd hb),rfl,rfl,hsafe⟩

theorem scan_map_prefix_not_cut_of_visited {n m idx de : Int}
    {f t w fn tn wn first link lc ep lc' ep' visited : List Int} {g : G} {s : St} {M M' : partial_map}
    (hg : array_graph n m f t w g) (hvalid : gvalid g) (hd : directed_array_graph g fn tn wn)
    (hv : visited_matches_state g s visited)
    (hs : scan_minIndex_adjacency_map_prefix_update g s fn first link tn wn idx de lc ep M lc' ep' M')
    (hne : de ≠ -1) (hz : Znth (Znth de tn 0) visited 0 ≠ 0) :
    ¬ is_cut_edge_to_vertex g s (Znth de tn 0) (de/2) := by
  have hm := (vertex_directed_edges_In g fn idx de).mp
    (scan_minIndex_adjacency_prefix_current_in hne (scan_minIndex_adjacency_map_prefix_to_scan hs))
  have he := array_graph_directed_edge_valid hg (by simpa only [array_graph_edge_count hg] using hm.1)
  have hstep := directed_array_graph_step hd hvalid hm.1 he
  intro hc
  exact hc.1 ((hv _ (step_vvalid2 g _ _ _ hstep)).mp hz)

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_heap_lib
