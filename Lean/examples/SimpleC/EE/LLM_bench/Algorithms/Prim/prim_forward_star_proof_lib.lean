import SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib

namespace SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
open AUXLib SumLib GraphLib G MaxMinLib
set_option maxHeartbeats 800000

theorem range_aux_length (n : Nat) (lo : Int) : (Zrange_aux lo n).length = n := by
  induction n generalizing lo with
  | zero => rfl
  | succ n ih => simp only [Zrange_aux, List.length_cons, ih]

theorem range_length (n : Int) (hn : 0 ≤ n) : Zlength (Zrange 0 n) = n := by
  simp only [Zrange, Zlength, range_aux_length, Int.sub_zero, Int.ofNat_eq_coe,
    Int.toNat_of_nonneg hn]

theorem array_graph_edge_count {n m : Int} {f t w : List Int} {g : G}
    (h : array_graph n m f t w g) : graph_edge_count g = m := by
  rw [graph_edge_count, h.2.1, range_length m h.2.2.2.1]

theorem array_graph_vertex_count {n m : Int} {f t w : List Int} {g : G}
    (h : array_graph n m f t w g) : Zlength g.graph_vertices = n := by
  rw [h.1, range_length n h.2.2.1]

theorem array_graph_vertex_range {n m v : Int} {f t w : List Int} {g : G}
    (h : array_graph n m f t w g) (hv : v ∈ g.graph_vertices) : 0 ≤ v ∧ v < n := by
  rw [h.1] at hv
  exact (In_Zrange 0 n v).mpr hv

theorem array_graph_vertex_in {n m v : Int} {f t w : List Int} {g : G}
    (h : array_graph n m f t w g) (hv : 0 ≤ v ∧ v < n) : v ∈ g.graph_vertices := by
  rw [h.1]
  exact (In_Zrange 0 n v).mp hv

theorem array_graph_gvalid {n m : Int} {f t w : List Int} {g : G}
    (h : array_graph n m f t w g)
    (hf : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀ e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n) : gvalid g := by
  intro e he
  have hem : e ∈ Zrange 0 m := by rwa [← h.2.1]
  have heb := (In_Zrange 0 m e).mpr hem
  rcases h.2.2.2.2.2.2.2 e hem with ⟨hef, het, _⟩
  refine ⟨g.graph_from e, g.graph_to e, he, ?_, Or.inl ⟨rfl, rfl⟩⟩
  constructor
  · apply array_graph_vertex_in h
    rw [edge_src, hef]
    exact hf e heb
  · apply array_graph_vertex_in h
    rw [edge_dst, het]
    exact ht e heb

theorem directed_array_graph_prefix_0_nil (g : G) (h : 0 ≤ graph_edge_count g) :
    directed_array_graph_prefix 0 g [] [] [] := by
  refine ⟨⟨le_refl 0, h⟩, rfl, rfl, rfl, ?_⟩
  intro e he
  change Int at e
  change 0 ≤ e ∧ e < 0 at he
  omega

theorem directed_array_graph_prefix_finish {g : G} {f t w : List Int} {b : Int}
    (h : directed_array_graph_prefix b g f t w) (hb : graph_edge_count g ≤ b) :
    directed_array_graph g f t w := by
  have hle : b ≤ graph_edge_count g := h.1.2
  have he : b = graph_edge_count g := le_antisymm hle hb
  unfold directed_array_graph
  rwa [← he]

theorem directed_prefix_even_index_range {e b len : Int}
    (hl : len = 2 * b) (he : 0 ≤ e ∧ e < b) : 0 ≤ 2 * e ∧ 2 * e < len := by omega

theorem directed_prefix_odd_index_range {e b len : Int}
    (hl : len = 2 * b) (he : 0 ≤ e ∧ e < b) : 0 ≤ 2 * e + 1 ∧ 2 * e + 1 < len := by omega

theorem inserted_vertex_directed_edges_In (b : Int) (f : List Int) (v e : Int) :
    e ∈ inserted_vertex_directed_edges b f v ↔ (0 ≤ e ∧ e < b) ∧ Znth e f 0 = v := by
  simp only [inserted_vertex_directed_edges, List.mem_filter, decide_eq_true_eq, ← In_Zrange]

theorem vertex_directed_edges_In (g : G) (f : List Int) (v e : Int) :
    e ∈ vertex_directed_edges g f v ↔
      (0 ≤ e ∧ e < 2 * graph_edge_count g) ∧ Znth e f 0 = v :=
  inserted_vertex_directed_edges_In _ _ _ _

theorem is_link_chain_minus1_inv {link l : List Int} (h : is_link_chain link (-1) l) : l = [] := by
  cases h with
  | nil => rfl
  | cons cur l hne ht => exact (hne rfl).elim

theorem scan_directed_edges_update_app {g : G} {s : St} {t w l1 l2 a b c d e f : List Int}
    (h1 : scan_directed_edges_update g s t w l1 a b c d)
    (h2 : scan_directed_edges_update g s t w l2 c d e f) :
    scan_directed_edges_update g s t w (l1 ++ l2) a b e f := by
  induction h1 with
  | nil => exact h2
  | cons de rest lc0 ep0 lc1 ep1 lc2 ep2 hone hrest ih =>
    exact .cons de (rest ++ l2) lc0 ep0 lc1 ep1 e f hone (ih h2)

theorem scan_minIndex_adjacency_prefix_start {g : G} {s : St} {f first link t w lc ep : List Int}
    {v : Int} (h : first_link_matches_vertex_directed_edges g f first link)
    (hv : v ∈ g.graph_vertices) :
    scan_minIndex_adjacency_prefix_update g s f first link t w v (Znth v first 0) lc ep lc ep := by
  obtain ⟨cl, hc, hp⟩ := h v hv
  exact ⟨[], cl, hc, hc, hp, .nil lc ep⟩

theorem scan_minIndex_adjacency_prefix_finish {g : G} {s : St}
    {f first link t w lc0 ep0 lc1 ep1 : List Int} {v : Int}
    (h : scan_minIndex_adjacency_prefix_update g s f first link t w v (-1) lc0 ep0 lc1 ep1) :
    scan_minIndex_adjacency_update g s f first link t w v lc0 ep0 lc1 ep1 := by
  obtain ⟨done, rest, hc, hr, hp, hs⟩ := h
  have he := is_link_chain_minus1_inv hr
  subst rest
  simp only [List.append_nil] at hc hp
  exact ⟨done, hc, hp, hs⟩

theorem scan_minIndex_adjacency_prefix_step {g : G} {s : St}
    {f first link t w lc0 ep0 lc1 ep1 lc2 ep2 : List Int} {v e : Int}
    (he : e ≠ -1)
    (h : scan_minIndex_adjacency_prefix_update g s f first link t w v e lc0 ep0 lc1 ep1)
    (ho : scan_one_directed_edge_update g s t w lc1 ep1 e lc2 ep2) :
    scan_minIndex_adjacency_prefix_update g s f first link t w v (Znth e link 0) lc0 ep0 lc2 ep2 := by
  obtain ⟨done, rest, hc, hr, hp, hs⟩ := h
  cases hr with
  | nil => exact (he rfl).elim
  | cons e rest hne htail =>
    refine ⟨done ++ [e], rest, ?_, htail, ?_, ?_⟩
    · simpa only [List.append_assoc, List.singleton_append] using hc
    · simpa only [List.append_assoc, List.singleton_append] using hp
    · exact scan_directed_edges_update_app hs (.cons e [] lc1 ep1 lc2 ep2 lc2 ep2 ho (.nil lc2 ep2))

theorem scan_minIndex_adjacency_prefix_current_in {g : G} {s : St}
    {f first link t w lc0 ep0 lc1 ep1 : List Int} {v e : Int}
    (he : e ≠ -1)
    (h : scan_minIndex_adjacency_prefix_update g s f first link t w v e lc0 ep0 lc1 ep1) :
    e ∈ vertex_directed_edges g f v := by
  obtain ⟨done, rest, _, hr, hp, _⟩ := h
  cases hr with
  | nil => exact (he rfl).elim
  | cons e rest hne htail =>
    exact hp.mem_iff.mp (List.mem_append_right _ List.mem_cons_self)

theorem scan_one_directed_edge_update_lengths {g : G} {s : St}
    {t w lc0 ep0 lc1 ep1 : List Int} {e : Int}
    (h : scan_one_directed_edge_update g s t w lc0 ep0 e lc1 ep1) :
    Zlength lc1 = Zlength lc0 ∧ Zlength ep1 = Zlength ep0 := by
  rcases h with ⟨_, _, rfl, rfl⟩ | ⟨_, rfl, rfl⟩
  · exact ⟨Zlength_replace_Znth _ _ _, Zlength_replace_Znth _ _ _⟩
  · exact ⟨rfl, rfl⟩

theorem Znth_append_left (l r : List Int) (i : Int) (h : 0 ≤ i ∧ i < Zlength l) :
    Znth i (l ++ r) 0 = Znth i l 0 := by
  simp only [Znth, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by change i.toNat < l.length; change 0 ≤ i ∧ i < (l.length : Int) at h; omega)]

theorem Znth_append_two_first (l : List Int) (a b : Int) :
    Znth (Zlength l) ((l ++ [a]) ++ [b]) 0 = a := by
  rw [List.append_assoc, app_Znth2 0 l ([a] ++ [b]) (Zlength l) (le_refl _)]
  simp only [Int.sub_self, Znth, Int.toNat_zero, List.singleton_append, List.getD_cons_zero]

theorem Znth_append_two_second (l : List Int) (a b : Int) :
    Znth (Zlength l + 1) ((l ++ [a]) ++ [b]) 0 = b := by
  rw [List.append_assoc, app_Znth2 0 l ([a] ++ [b]) (Zlength l + 1) (by omega)]
  rw [show Zlength l + 1 - Zlength l = 1 by omega]
  simp only [Znth, List.singleton_append]
  rfl

theorem directed_array_graph_prefix_snoc {n m i : Int} {f t w fn tn wn : List Int} {g : G}
    (hg : array_graph n m f t w g) (hp : directed_array_graph_prefix i g fn tn wn)
    (hi : 0 ≤ i ∧ i < m) :
    directed_array_graph_prefix (i + 1) g
      ((fn ++ [Znth i f 0]) ++ [Znth i t 0])
      ((tn ++ [Znth i t 0]) ++ [Znth i f 0])
      ((wn ++ [Znth i w 0]) ++ [Znth i w 0]) := by
  obtain ⟨hb, hf, ht, hw, hd⟩ := hp
  have hm := array_graph_edge_count hg
  refine ⟨⟨show (0 : Int) ≤ i+1 by omega, show i+1 ≤ graph_edge_count g by omega⟩, ?_, ?_, ?_, ?_⟩
  · simp only [Zlength_app, Zlength_cons, Zlength_nil]; omega
  · simp only [Zlength_app, Zlength_cons, Zlength_nil]; omega
  · simp only [Zlength_app, Zlength_cons, Zlength_nil]; omega
  · intro e he
    change Int at e
    change 0 ≤ e ∧ e < i + 1 at he
    by_cases hei : e < i
    · have hold := hd e ⟨he.1, hei⟩
      simp (disch := (try simp only [Zlength_app, Zlength_cons, Zlength_nil]); omega)
        only [Znth_append_left]
      exact hold
    · have hei : e = i := by omega
      subst e
      obtain ⟨hgf, hgt, hgw⟩ := hg.2.2.2.2.2.2.2 i ((In_Zrange 0 m i).mp hi)
      constructor
      · rw [← hf, Znth_append_two_first]; exact hgf.symm
      constructor
      · rw [← ht, Znth_append_two_first]; exact hgt.symm
      constructor
      · rw [← hw, Znth_append_two_first]; exact hgw.symm
      constructor
      · rw [← hf, Znth_append_two_second]; exact hgt.symm
      constructor
      · rw [← ht, Znth_append_two_second]; exact hgf.symm
      · rw [← hw, Znth_append_two_second]; exact hgw.symm

theorem array_graph_directed_edge_valid {n m de : Int} {f t w : List Int} {g : G}
    (h : array_graph n m f t w g) (hd : 0 ≤ de ∧ de < 2*m) : evalid g (de/2) := by
  change de / 2 ∈ g.graph_edges
  rw [h.2.1, ← In_Zrange]
  omega

theorem directed_edge_div2_bound {g : G} {de : Int}
    (h : 0 ≤ de ∧ de < 2 * graph_edge_count g) : 0 ≤ de/2 ∧ de/2 < graph_edge_count g := by
  omega

theorem directed_array_graph_endpoints {g : G} {f t w : List Int} {de : Int}
    (h : directed_array_graph g f t w) (hd : 0 ≤ de ∧ de < 2 * graph_edge_count g) :
    (Znth de f 0 = g.graph_from (de/2) ∧ Znth de t 0 = g.graph_to (de/2)) ∨
    (Znth de f 0 = g.graph_to (de/2) ∧ Znth de t 0 = g.graph_from (de/2)) := by
  obtain ⟨hf, ht, hw, hf', ht', hw'⟩ := h.2.2.2.2 (de/2) (directed_edge_div2_bound hd)
  have he : de = 2*(de/2) ∨ de = 2*(de/2)+1 := by omega
  rcases he with he | he
  · exact Or.inl ⟨by simpa only [← he] using hf, by simpa only [← he] using ht⟩
  · exact Or.inr ⟨by simpa only [← he] using hf', by simpa only [← he] using ht'⟩

theorem directed_array_graph_step {g : G} {f t w : List Int} {de : Int}
    (h : directed_array_graph g f t w) (hg : gvalid g)
    (hd : 0 ≤ de ∧ de < 2 * graph_edge_count g) (he : evalid g (de/2)) :
    step_aux g (de/2) (Znth de f 0) (Znth de t 0) := by
  obtain ⟨u,v,hs⟩ := hg (de/2) he
  exact ⟨he, hs.2.1, directed_array_graph_endpoints h hd⟩

theorem directed_array_graph_weight {g : G} {f t w : List Int} {de : Int}
    (h : directed_array_graph g f t w) (hd : 0 ≤ de ∧ de < 2 * graph_edge_count g) :
    weight g (de/2) = some (Znth de w 0) := by
  obtain ⟨hf, ht, hw, hf', ht', hw'⟩ := h.2.2.2.2 (de/2) (directed_edge_div2_bound hd)
  change some (g.graph_weight (de/2)) = some (Znth de w 0)
  congr 1
  have he : de = 2*(de/2) ∨ de = 2*(de/2)+1 := by omega
  rcases he with he | he
  · simpa only [← he] using hw.symm
  · simpa only [← he] using hw'.symm

theorem directed_array_graph_from_range {n m de : Int} {f t w fn tn wn : List Int} {g : G}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hf : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (he : 0 ≤ de ∧ de < 2*m) : 0 ≤ Znth de fn 0 ∧ Znth de fn 0 < n := by
  have hb : 0 ≤ de ∧ de < 2*graph_edge_count g := by rwa [array_graph_edge_count hg]
  have hv := GraphLib.step_vvalid1 g (de/2) (Znth de fn 0) (Znth de tn 0)
    (directed_array_graph_step hd (array_graph_gvalid hg hf ht) hb (array_graph_directed_edge_valid hg he))
  exact array_graph_vertex_range hg hv

theorem directed_array_graph_to_range {n m de : Int} {f t w fn tn wn : List Int} {g : G}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hf : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (he : 0 ≤ de ∧ de < 2*m) : 0 ≤ Znth de tn 0 ∧ Znth de tn 0 < n := by
  have hb : 0 ≤ de ∧ de < 2*graph_edge_count g := by rwa [array_graph_edge_count hg]
  have hv := GraphLib.step_vvalid2 g (de/2) (Znth de fn 0) (Znth de tn 0)
    (directed_array_graph_step hd (array_graph_gvalid hg hf ht) hb (array_graph_directed_edge_valid hg he))
  exact array_graph_vertex_range hg hv

theorem directed_array_graph_weight_range {n m de : Int} {f t w fn tn wn : List Int} {g : G}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hw : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e w 0 ∧ Znth e w 0 < 1000000000)
    (he : 0 ≤ de ∧ de < 2*m) : 0 ≤ Znth de wn 0 ∧ Znth de wn 0 < 1000000000 := by
  have hb : 0 ≤ de ∧ de < 2*graph_edge_count g := by rwa [array_graph_edge_count hg]
  have hh : 0 ≤ de/2 ∧ de/2 < m := by omega
  have hdata := hg.2.2.2.2.2.2.2 (de/2) ((In_Zrange 0 m (de/2)).mp hh)
  have hweight := directed_array_graph_weight hd hb
  change some (g.graph_weight (de/2)) = some (Znth de wn 0) at hweight
  have heq : Znth de wn 0 = Znth (de/2) w 0 := (Option.some.inj hweight).symm.trans hdata.2.2
  rw [heq]
  exact hw _ hh

theorem first_link_matches_inserted_vertex_directed_edges_empty {g : G} {f first link : List Int}
    (hf : Zlength first = Zlength g.graph_vertices) (hl : Zlength link = 2*graph_edge_count g)
    (hfirst : ∀ v, v ∈ g.graph_vertices → Znth v first 0 = -1) :
    first_link_matches_inserted_vertex_directed_edges g 0 f first link := by
  refine ⟨hf, hl, ⟨le_refl 0, Zlength_nonneg link⟩, ?_⟩
  intro v hv
  refine ⟨[], ?_, List.Perm.refl []⟩
  unfold is_first_link_chain
  rw [hfirst v hv]
  exact .nil

theorem range_snoc (j : Int) (hj : 0 ≤ j) : Zrange 0 (j+1) = Zrange 0 j ++ [j] := by
  unfold Zrange
  rw [show (j+1-0).toNat = j.toNat+1 by omega, show (j-0).toNat = j.toNat by omega, Zrange_aux_app]
  simp only [Int.ofNat_eq_coe, Int.toNat_of_nonneg hj, Int.zero_add, Zrange_aux, List.append_nil]

theorem inserted_vertex_directed_edges_snoc_same {i u : Int} {f : List Int}
    (hi : 0 ≤ i) (hu : Znth i f 0 = u) :
    inserted_vertex_directed_edges (i+1) f u = inserted_vertex_directed_edges i f u ++ [i] := by
  simp only [inserted_vertex_directed_edges, range_snoc i hi, List.filter_append,
    List.filter_cons, List.filter_nil, hu, decide_true, Bool.true_eq, ↓reduceIte]

theorem inserted_vertex_directed_edges_snoc_diff {i u v : Int} {f : List Int}
    (hi : 0 ≤ i) (hu : Znth i f 0 = u) (hv : v ≠ u) :
    inserted_vertex_directed_edges (i+1) f v = inserted_vertex_directed_edges i f v := by
  simp only [inserted_vertex_directed_edges, range_snoc i hi, List.filter_append,
    List.filter_cons, List.filter_nil, hu, Ne.symm hv, decide_false, Bool.false_eq_true,
    ↓reduceIte, List.append_nil]

theorem is_link_chain_replace_fresh {link l : List Int} {fresh old_next cur : Int}
    (hc : is_link_chain link cur l) (hf : 0 ≤ fresh ∧ fresh < Zlength link)
    (hr : ∀ e, e ∈ l → 0 ≤ e ∧ e < fresh) :
    is_link_chain (replace_Znth fresh old_next link) cur l := by
  induction hc with
  | nil => exact .nil
  | cons cur rest hne ht ih =>
    refine .cons cur rest hne ?_
    have hb := hr cur List.mem_cons_self
    rw [Znth_replace_Znth_Diff 0 link fresh cur old_next hf (by omega) (by omega)]
    exact ih (fun e he => hr e (List.mem_cons_of_mem cur he))

theorem first_link_matches_inserted_vertex_directed_edges_insert {g : G}
    {b u : Int} {f first link : List Int}
    (h : first_link_matches_inserted_vertex_directed_edges g b f first link)
    (hu : u ∈ g.graph_vertices)
    (hvr : ∀ v, v ∈ g.graph_vertices → 0 ≤ v ∧ v < Zlength first)
    (hb : 0 ≤ b ∧ b < Zlength link) (hfrom : Znth b f 0 = u) :
    first_link_matches_inserted_vertex_directed_edges g (b+1) f
      (replace_Znth u b first) (replace_Znth b (Znth u first 0) link) := by
  obtain ⟨hf, hl, hbound, hm⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [Zlength_replace_Znth] using hf
  · simpa only [Zlength_replace_Znth] using hl
  · change (0 : Int) ≤ b+1 ∧ b+1 ≤ Zlength (replace_Znth b (Znth u first 0) link)
    rw [Zlength_replace_Znth]
    omega
  · intro v hv
    obtain ⟨cl, hc, hp⟩ := hm v hv
    have hr : ∀ e, e ∈ cl → 0 ≤ e ∧ e < b := by
      intro e he
      exact ((inserted_vertex_directed_edges_In b f v e).mp (hp.mem_iff.mp he)).1
    by_cases hvu : v = u
    · subst v
      refine ⟨b :: cl, ?_, ?_⟩
      · unfold is_first_link_chain at hc ⊢
        rw [Znth_replace_Znth_Same 0 first u b (hvr u hu)]
        apply is_link_chain.cons b cl (show b ≠ (-1 : Int) by omega)
        rw [Znth_replace_Znth_Same 0 link b (Znth u first 0) hb]
        exact is_link_chain_replace_fresh hc hb hr
      · rw [inserted_vertex_directed_edges_snoc_same hb.1 hfrom]
        exact (hp.cons b).trans (List.perm_append_comm (l₁ := [b]) (l₂ := inserted_vertex_directed_edges b f u))
    · refine ⟨cl, ?_, ?_⟩
      · unfold is_first_link_chain at hc ⊢
        rw [Znth_replace_Znth_Diff 0 first u v b (hvr u hu) (hvr v hv) (Ne.symm hvu)]
        exact is_link_chain_replace_fresh hc hb hr
      · rw [inserted_vertex_directed_edges_snoc_diff hb.1 hfrom hvu]
        exact hp

theorem first_link_matches_inserted_vertex_directed_edges_finish {g : G} {f first link : List Int}
    (h : first_link_matches_inserted_vertex_directed_edges g (2*graph_edge_count g) f first link) :
    first_link_matches_vertex_directed_edges g f first link := h.2.2.2

theorem min_vertex_in_range_iff (g : G) (s : St) (j inf idx : Int) (cost parent : List Int) :
    min_vertex_in_range g s j inf idx cost parent ↔
    (idx = -1 ∧ ∀v, v ∈ Zrange 0 j → ¬ candidate_vertex g s cost parent inf v) ∨
    (candidate_vertex g s cost parent inf idx ∧ idx ∈ Zrange 0 j ∧
      ∀v, v ∈ Zrange 0 j → candidate_vertex g s cost parent inf v → Znth idx cost 0 ≤ Znth v cost 0) := by
  unfold min_vertex_in_range min_object_of_subset
  change (_ ∨ (_ ∧ _ ∧ (_ ∧ ∀ b, (_ ∧ _) → (_ : Int) ≤ _))) ↔ _
  tauto

theorem min_vertex_in_range_empty (g : G) (s : St) (inf : Int) (cost parent : List Int) :
    min_vertex_in_range g s 0 inf (-1) cost parent := by
  refine Or.inl ⟨rfl, ?_⟩
  intro v hv
  have h := (In_Zrange 0 0 v).mpr hv
  omega

theorem min_vertex_in_range_not_minus_one {n inf idx : Int} {g : G} {s : St} {cost parent : List Int}
    (hc : candidate_vertex_exists_in_range n g s cost parent inf)
    (hm : min_vertex_in_range g s n inf idx cost parent) : idx ≠ -1 := by
  rcases hm with ⟨_, hn⟩ | ⟨_, hi, _⟩
  · obtain ⟨v, hv, hc⟩ := hc
    exact (hn v hv hc).elim
  · have hb := (In_Zrange 0 n idx).mpr hi
    omega

theorem candidate_vertex_cost_lt {g : G} {s : St} {cost parent : List Int} {inf v : Int}
    (h : candidate_vertex g s cost parent inf v) : Znth v cost 0 < inf := h.2.2.2.2.1

theorem candidate_vertex_from_lowcost_lt_inf {n m inf v : Int} {f t w cost parent visited : List Int}
    {g : G} {s : St} (hg : array_graph n m f t w g)
    (hv : visited_matches_state g s visited) (hl : lowcost_parent_match g s cost parent inf)
    (hvb : 0 ≤ v ∧ v < n) (hv0 : Znth v visited 0 = 0) (hc : Znth v cost 0 < inf) :
    candidate_vertex g s cost parent inf v := by
  have hgv := array_graph_vertex_in hg hvb
  have hout : ¬ vvalid s.graph_in_state v := fun h => ((hv v hgv).mpr h) hv0
  refine ⟨hgv, hout, ?_⟩
  rcases hl.2 v hgv hout with ⟨de, hp, hne, hb, hlt, hm, hw⟩ | ⟨_, _, he⟩
  · unfold vertex_has_parent_edge
    rw [hp]
    exact ⟨hne, hb, hlt, hm, hw⟩
  · omega

theorem min_vertex_in_range_skip_not_candidate {g : G} {s : St} {j inf idx : Int} {cost parent : List Int}
    (hj : 0 ≤ j) (hno : ¬ candidate_vertex g s cost parent inf j)
    (hm : min_vertex_in_range g s j inf idx cost parent) :
    min_vertex_in_range g s (j+1) inf idx cost parent := by
  rw [min_vertex_in_range_iff] at hm ⊢
  rcases hm with ⟨he, hn⟩ | ⟨hc, hi, hmin⟩
  · refine Or.inl ⟨he, ?_⟩
    intro v hv
    have hb := (In_Zrange 0 (j+1) v).mpr hv
    by_cases he : v = j
    · exact he ▸ hno
    · exact hn v ((In_Zrange 0 j v).mp (by omega))
  · refine Or.inr ⟨hc, (In_Zrange 0 (j+1) idx).mp (by have h := (In_Zrange 0 j idx).mpr hi; omega), ?_⟩
    intro v hv hcv
    have hb := (In_Zrange 0 (j+1) v).mpr hv
    have he : v ≠ j := by intro he; subst v; exact hno hcv
    exact hmin v ((In_Zrange 0 j v).mp (by omega)) hcv

theorem min_vertex_in_range_skip_not_better_from_value {g : G} {s : St} {j inf best idx : Int}
    {cost parent : List Int} (hj : 0 ≤ j) (hm : min_vertex_in_range g s j inf idx cost parent)
    (hb : best ≤ Znth j cost 0) (hneg : idx = -1 → best = inf)
    (hpos : idx ≠ -1 → best = Znth idx cost 0) :
    min_vertex_in_range g s (j+1) inf idx cost parent := by
  rcases (min_vertex_in_range_iff _ _ _ _ _ _ _).mp hm with ⟨he,hn⟩ | ⟨hc,hi,hmin⟩
  · apply min_vertex_in_range_skip_not_candidate hj _ hm
    intro hc
    have hlt := candidate_vertex_cost_lt hc
    have h := hneg he
    omega
  · have hidx := (In_Zrange 0 j idx).mpr hi
    have he := hpos (by omega)
    rw [min_vertex_in_range_iff]
    refine Or.inr ⟨hc, (In_Zrange 0 (j+1) idx).mp (by omega), ?_⟩
    intro v hv hcv
    have hv' := (In_Zrange 0 (j+1) v).mpr hv
    by_cases hjv : v = j
    · subst v; omega
    · exact hmin v ((In_Zrange 0 j v).mp (by omega)) hcv

theorem min_vertex_in_range_take_current {g : G} {s : St} {j inf idx : Int} {cost parent : List Int}
    (hj : 0 ≤ j) (hc : candidate_vertex g s cost parent inf j)
    (hm : min_vertex_in_range g s j inf idx cost parent)
    (hbetter : idx ≠ -1 → Znth j cost 0 ≤ Znth idx cost 0) :
    min_vertex_in_range g s (j+1) inf j cost parent := by
  rw [min_vertex_in_range_iff] at hm ⊢
  refine Or.inr ⟨hc, (In_Zrange 0 (j+1) j).mp (by omega), ?_⟩
  intro v hv hcv
  have hv' := (In_Zrange 0 (j+1) v).mpr hv
  by_cases he : v = j
  · subst v; exact le_refl _
  · have hr := (In_Zrange 0 j v).mp (by omega)
    rcases hm with ⟨_,hn⟩ | ⟨_,hi,hmin⟩
    · exact (hn v hr hcv).elim
    · have hi' := (In_Zrange 0 j idx).mpr hi
      exact (hbetter (by omega)).trans (hmin v hr hcv)

theorem selected_parent_add_to_mst_vvalid {g : G} {s sn : St} {f t ep : List Int} {idx x : Int}
    (h : selected_parent_add_to_mst g s sn f t ep idx) :
    vvalid sn.graph_in_state x ↔ vvalid s.graph_in_state x ∨ x = idx := by
  obtain ⟨u,v,hp,ha⟩ := h
  obtain ⟨rfl,hu,_,_⟩ := hp
  rw [ha.addEdge_vvalid]
  constructor
  · rintro (hx | rfl | hx)
    · exact Or.inl hx
    · exact Or.inl hu
    · exact Or.inr hx
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inr hx)

theorem selected_parent_add_to_mst_minIndex_vvalid {g : G} {s sn : St} {f t ep : List Int} {idx : Int}
    (h : selected_parent_add_to_mst g s sn f t ep idx) : vvalid sn.graph_in_state idx :=
  (selected_parent_add_to_mst_vvalid h).mpr (Or.inr rfl)

theorem selected_parent_add_to_mst_visited_matches {g : G} {s sn : St} {f t ep visited : List Int} {idx : Int}
    (h : selected_parent_add_to_mst g s sn f t ep idx)
    (hv : visited_matches_state g s visited) (hi : 0 ≤ idx ∧ idx < Zlength visited)
    (hb : ∀v, v ∈ g.graph_vertices → 0 ≤ v ∧ v < Zlength visited) :
    visited_matches_state g sn (replace_Znth idx 1 visited) := by
  intro v hgv
  rw [selected_parent_add_to_mst_vvalid h]
  by_cases he : v = idx
  · subst v
    rw [Znth_replace_Znth_Same 0 visited idx 1 hi]
    exact ⟨fun _ => Or.inr rfl, fun _ => by omega⟩
  · rw [Znth_replace_Znth_Diff 0 visited idx v 1 hi (hb v hgv) (Ne.symm he)]
    exact ⟨fun h => Or.inl ((hv v hgv).mp h), fun h => (hv v hgv).mpr (h.resolve_right he)⟩

theorem cut_edges_covered_by_candidates {n m inf : Int} {f t w cost parent : List Int} {g : G} {s : St}
    (hg : array_graph n m f t w g) (hl : lowcost_parent_match g s cost parent inf)
    {e : Int} (hc : is_cut_edge g s e) :
    ∃v, v ∈ Zrange 0 n ∧ candidate_vertex g s cost parent inf v ∧ is_cut_edge_to_vertex g s v e := by
  obtain ⟨u,v,hu,hv,hs⟩ := hc
  have hgv : v ∈ g.graph_vertices := step_vvalid2 g e u v hs
  have ht : is_cut_edge_to_vertex g s v e := by
    refine ⟨hv, ?_, u,v,hu,hv,hs⟩
    rcases hs.2.2 with ⟨_,he⟩ | ⟨_,he⟩
    · exact Or.inr he.symm
    · exact Or.inl he.symm
  refine ⟨v, (In_Zrange 0 n v).mp (array_graph_vertex_range hg hgv), ⟨hgv,hv,?_⟩, ht⟩
  rcases hl.2 v hgv hv with ⟨de, hp, hn, hb, hc, hm, hw⟩ | ⟨hn,_⟩
  · unfold vertex_has_parent_edge
    rw [hp]
    exact ⟨hn,hb,hc,hm,hw⟩
  · exact (hn e ht).elim

theorem min_vertex_parent_is_min_cut_edge {n m inf idx : Int} {f t w cost parent : List Int} {g : G} {s : St}
    (hg : array_graph n m f t w g) (hl : lowcost_parent_match g s cost parent inf)
    (hmin : min_vertex_in_range g s n inf idx cost parent) (hne : idx ≠ -1) :
    selected_parent_edge_is_min_cut_edge g s parent idx := by
  rcases (min_vertex_in_range_iff _ _ _ _ _ _ _).mp hmin with ⟨he,_⟩ | ⟨hc,_,hbest⟩
  · exact (hne he).elim
  · have hp := hc.2.2
    refine ⟨hp.2.2.2.1.1.2.2, ?_⟩
    intro e he
    obtain ⟨v,hv,hcv,hcut⟩ := cut_edges_covered_by_candidates hg hl he
    have hsmall := hcv.2.2.2.2.2.1.2 e hcut
    have hweight := hcv.2.2.2.2.2.2
    rw [hp.2.2.2.2]
    apply Z_op_le_trans _ (some (Znth v cost 0)) _
    · exact hbest v hv hcv
    · rw [← hweight]
      exact hsmall

theorem is_cut_edge_to_vertex_pair {g : G} {s : St} {f t ep : List Int} {idx : Int}
    (hc : is_cut_edge_to_vertex g s idx (Znth idx ep 0 / 2)) :
    ∃u, selected_parent_pair g s f t ep idx u idx := by
  obtain ⟨hout,hend,u,v,hu,hv,hs⟩ := hc
  refine ⟨u,rfl,hu,hout,?_⟩
  have he : v = idx := by
    rcases hs.2.2 with ⟨hue,hve⟩ | ⟨hue,hve⟩
    · rcases hend with he | he
      · exact (hout ((hue.trans he) ▸ hu)).elim
      · exact hve.trans he
    · rcases hend with he | he
      · exact hve.trans he
      · exact (hout ((hue.trans he) ▸ hu)).elim
  exact he ▸ hs

theorem addEdge_gvalid_concrete (g h : G) (u v e : Int) (hg : gvalid g) (ha : addEdge g h u v e) : gvalid h := by
  intro a he
  rcases (ha.addEdge_evalid a).mp he with he | he
  · obtain ⟨x,y,hs⟩ := hg a he
    exact ⟨x,y,(ha.addEdge_step_aux x y a).mpr (Or.inl hs)⟩
  · subst a
    exact ⟨u,v,addEdge_new_step_uv g h u v e ha⟩

instance addEdgeGValid_instance : addEdgeGValid G V E := ⟨addEdge_gvalid_concrete⟩

theorem addEdge_connected_preserve (g h : G) (u v e : Int) (hg : gvalid g)
    (hc : connected g) (hu : vvalid g u) (ha : addEdge g h u v e) : connected h := by
  have old (x y : Int) (hx : vvalid g x) (hy : vvalid g y) : reachable h x y :=
    sub_reachable g h (g_valid1 := hg) (addEdge_subgraph g h u v e ha) x y (hc x y hx hy)
  have into (x : Int) (hx : vvalid h x) : reachable h x u := by
    rcases (ha.addEdge_vvalid x).mp hx with hx | rfl | rfl
    · exact old x u hx hu
    · exact ⟨0,rfl⟩
    · exact step_rt h _ _ ⟨e,addEdge_new_step_vu g h _ _ e ha⟩
  have outof (x : Int) (hx : vvalid h x) : reachable h u x := by
    rcases (ha.addEdge_vvalid x).mp hx with hx | rfl | rfl
    · exact old u x hu hx
    · exact ⟨0,rfl⟩
    · exact step_rt h _ _ ⟨e,addEdge_new_step_uv g h _ _ e ha⟩
  exact fun x y hx hy => reachable_trans x u y (into x hx) (outof y hy)

theorem selected_parent_add_to_mst_growing {g : G} {s sn : St} {f t ep : List Int} {idx : Int}
    (hg : growing_subgraph_state g s) (ha : selected_parent_add_to_mst g s sn f t ep idx) :
    growing_subgraph_state g sn := by
  obtain ⟨u,v,⟨hv,hu,hout,hs⟩,ha⟩ := ha
  refine ⟨addEdge_gvalid_concrete _ _ u v _ hg.1 ha,
    addEdge_connected_preserve _ _ u v _ hg.1 hg.2.1 hu ha, ?_⟩
  constructor
  · intro x hx
    rcases (ha.addEdge_vvalid x).mp hx with hx | rfl | rfl
    · exact hg.2.2.subgraph2_vertex x hx
    · exact step_vvalid1 g _ _ _ hs
    · exact step_vvalid2 g _ _ _ hs
  · intro x y a hxy
    rcases (ha.addEdge_step_aux x y a).mp hxy with hxy | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact hg.2.2.subgraph2_step_aux x y a hxy
    · exact hs
    · exact step_sym g _ _ _ hs

theorem selected_parent_add_to_mst_vertex_perm {g : G} {s sn : St} {f t ep : List Int} {idx : Int}
    (hg : growing_subgraph_state g s) (ha : selected_parent_add_to_mst g s sn f t ep idx) :
    (bijective_listV sn.graph_in_state).Perm (idx :: bijective_listV s.graph_in_state) := by
  have ht := selected_parent_add_to_mst_growing hg ha
  obtain ⟨u,v,⟨rfl,hu,hout,_⟩,ha⟩ := ha
  exact addEdge_vlist_permutation _ _ u v _ hu hout ha _ _
    (bijective_listV_NoDup _ hg.1) (bijective_vertices _ hg.1)
    (bijective_listV_NoDup _ ht.1) (bijective_vertices _ ht.1)

theorem selected_parent_add_to_mst_state_vertex_count {g : G} {s sn : St} {f t ep : List Int} {idx : Int}
    (hg : growing_subgraph_state g s) (ha : selected_parent_add_to_mst g s sn f t ep idx) :
    state_vertex_count sn = state_vertex_count s + 1 := by
  have hl := (selected_parent_add_to_mst_vertex_perm hg ha).length_eq
  simp only [List.length_cons] at hl
  unfold state_vertex_count Zlength
  simp only [Int.ofNat_eq_coe]
  omega

theorem empty_graph_valid_of (g : G) (src : Int) : gvalid (empty_graph_of g src) := by
  intro e he
  exact (List.not_mem_nil he).elim

theorem initSt_vvalid (g : G) (src v : Int) : vvalid (initSt g src).graph_in_state v ↔ v = src :=
  List.mem_singleton

theorem initSt_growing_subgraph_state {g : G} {src : Int} (h : PrimEnv g src) :
    growing_subgraph_state g (initSt g src) := by
  refine ⟨empty_graph_valid_of g src, ?_, ?_⟩
  · intro x y hx hy
    have hx' := (initSt_vvalid g src x).mp hx
    have hy' := (initSt_vvalid g src y).mp hy
    exact ⟨0,hx'.trans hy'.symm⟩
  · constructor
    · intro v hv
      have he := (initSt_vvalid g src v).mp hv
      exact he ▸ h.prim_src_valid
    · intro x y e hs
      exact (List.not_mem_nil hs.1).elim

theorem initSt_vertices (g : G) (src : Int) : bijective_listV (initSt g src).graph_in_state = [src] := by
  have hn := bijective_listV_NoDup (initSt g src).graph_in_state (empty_graph_valid_of g src)
  have hp : (bijective_listV (initSt g src).graph_in_state).Perm [src] := by
    apply (List.perm_ext_iff_of_nodup hn (List.nodup_singleton src)).mpr
    intro v
    exact (bijective_vertices (initSt g src).graph_in_state (empty_graph_valid_of g src) v).trans
      ((initSt_vvalid g src v).trans List.mem_singleton.symm)
  exact List.perm_singleton.mp hp

theorem initSt_state_vertex_count (g : G) (src : Int) : state_vertex_count (initSt g src) = 1 := by
  unfold state_vertex_count
  rw [initSt_vertices]
  rfl

theorem initSt_parent_edges_match_state (g : G) (src : Int) (ep : List Int) :
    parent_edges_match_state g src (initSt g src) ep := by
  refine ⟨(initSt_vvalid g src src).mpr rfl, ?_, ?_⟩
  · intro v hv hne hs
    exact (hne ((initSt_vvalid g src v).mp hs)).elim
  · intro e
    constructor
    · intro he
      exact (List.not_mem_nil he).elim
    · rintro ⟨v,hv,hne,hs,_⟩
      exact (hne ((initSt_vvalid g src v).mp hs)).elim

def add_edge_graph (g : G) (u v e : Int) : G :=
  ⟨fun a => if a=e then u else g.graph_from a,
   fun a => if a=e then v else g.graph_to a,
   g.graph_weight, u::v::g.graph_vertices, e::g.graph_edges⟩

theorem add_edge_graph_addEdge (g : G) (u v e : Int) (hg : gvalid g) (he : ¬ evalid g e) :
    addEdge g (add_edge_graph g u v e) u v e := by
  have endpoints (a : Int) (ha : a ∈ g.graph_edges) : edge_endpoints_valid g a := by
    obtain ⟨x,y,hxy⟩ := hg a ha
    exact hxy.2.1
  constructor
  · intro x
    change x ∈ u::v::g.graph_vertices ↔ x ∈ g.graph_vertices ∨ x=u ∨ x=v
    simp only [List.mem_cons]
    tauto
  · intro a
    change a ∈ e::g.graph_edges ↔ a ∈ g.graph_edges ∨ a=e
    simp only [List.mem_cons, or_comm]
  · intro x y a
    change graph_step (add_edge_graph g u v e) a x y ↔
      graph_step g a x y ∨ (a=e ∧ ((x=u ∧ y=v) ∨ (x=v ∧ y=u)))
    by_cases hae : a=e
    · subst a
      have hno : ¬ e ∈ g.graph_edges := he
      simp only [graph_step, edge_endpoints_valid, edge_src, edge_dst, add_edge_graph,
        if_pos rfl, List.mem_cons, true_or, or_true, hno, false_and, false_or, true_and]
      simp only [ite_true, eq_self, true_or, or_true, true_and]
    · have hrev : ¬ a=e := hae
      simp only [graph_step, edge_endpoints_valid, edge_src, edge_dst, add_edge_graph,
        if_neg hae, List.mem_cons, hrev, false_or, false_and, or_false]
      constructor
      · rintro ⟨ha,_,hxy⟩
        exact ⟨ha,endpoints a ha,hxy⟩
      · rintro ⟨ha,⟨hf,ht⟩,hxy⟩
        exact ⟨ha,⟨Or.inr (Or.inr hf), Or.inr (Or.inr ht)⟩,hxy⟩

theorem cut_edge_not_evalid_in_state {g : G} {s : St} {u v e : Int}
    (hg : gvalid g) (hs : growing_subgraph_state g s)
    (hv : ¬vvalid s.graph_in_state v) (hstep : step_aux g e u v) : ¬evalid s.graph_in_state e := by
  intro he
  obtain ⟨x,y,hxy⟩ := hs.1 e he
  have hxyg := hs.2.2.subgraph2_step_aux x y e hxy
  rcases step_aux_unique_undirected g e u v x y hg hstep hxyg with ⟨hx,hy⟩ | ⟨hx,hy⟩
  · exact hv (hy ▸ step_vvalid2 s.graph_in_state e x y hxy)
  · exact hv (hy ▸ step_vvalid1 s.graph_in_state e x y hxy)

theorem selected_parent_add_to_mst_exists {g : G} {s : St} {f t ep : List Int} {idx u v : Int}
    (hg : gvalid g) (hs : growing_subgraph_state g s)
    (hp : selected_parent_pair g s f t ep idx u v) :
    ∃sn, selected_parent_add_to_mst g s sn f t ep idx := by
  refine ⟨⟨add_edge_graph s.graph_in_state u v (Znth idx ep 0 / 2)⟩,u,v,hp,?_⟩
  exact add_edge_graph_addEdge _ u v _ hs.1
    (cut_edge_not_evalid_in_state hg hs hp.2.2.1 hp.2.2.2)

def add_scanned_edge_for_vertex (g : G) (s : St) (t : List Int)
    (edges : Int → Int → Prop) (de v e : Int) : Prop :=
  edges v e ∨ (v = Znth de t 0 ∧ e = de/2 ∧ is_cut_edge_to_vertex g s v e)

def add_scanned_edges_for_vertex (g : G) (s : St) (t : List Int)
    (edges : Int → Int → Prop) : List Int → Int → Int → Prop
  | [] => edges
  | de :: rest => add_scanned_edges_for_vertex g s t (add_scanned_edge_for_vertex g s t edges de) rest

theorem lowcost_parent_match_by_iff {g : G} {eligible1 eligible2 : Int → Prop}
    {edges1 edges2 : Int → Int → Prop} {lc ep : List Int} {inf : Int}
    (h : lowcost_parent_match_by g eligible1 edges1 lc ep inf)
    (hel : ∀v, v ∈ g.graph_vertices → eligible2 v → eligible1 v)
    (hed : ∀v e, v ∈ g.graph_vertices → eligible2 v → (edges1 v e ↔ edges2 v e)) :
    lowcost_parent_match_by g eligible2 edges2 lc ep inf := by
  refine ⟨h.1, ?_⟩
  intro v hv he
  rcases h.2 v hv (hel v hv he) with ⟨de,hp,hn,hb,hl,hm,hw⟩ | ⟨hno,hp,hl⟩
  · exact Or.inl ⟨de,hp,hn,hb,hl,⟨(hed v _ hv he).mp hm.1,
      fun e he' => hm.2 e ((hed v e hv he).mpr he')⟩,hw⟩
  · exact Or.inr ⟨fun e he' => hno e ((hed v e hv he).mpr he'), hp, hl⟩

theorem scan_one_directed_edge_update_other_vertex {g : G} {s : St} {t w lc0 ep0 lc1 ep1 : List Int}
    {de v : Int} (h : scan_one_directed_edge_update g s t w lc0 ep0 de lc1 ep1)
    (htl : 0 ≤ Znth de t 0 ∧ Znth de t 0 < Zlength lc0)
    (hte : 0 ≤ Znth de t 0 ∧ Znth de t 0 < Zlength ep0)
    (hvl : 0 ≤ v ∧ v < Zlength lc0) (hve : 0 ≤ v ∧ v < Zlength ep0)
    (hne : v ≠ Znth de t 0) : Znth v lc1 0 = Znth v lc0 0 ∧ Znth v ep1 0 = Znth v ep0 0 := by
  rcases h with ⟨_,_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · exact ⟨Znth_replace_Znth_Diff 0 lc0 _ _ _ htl hvl (Ne.symm hne),
      Znth_replace_Znth_Diff 0 ep0 _ _ _ hte hve (Ne.symm hne)⟩
  · exact ⟨rfl,rfl⟩

theorem scan_one_directed_edge_update_lowcost_parent_match_by {g : G} {s : St}
    {t w lc0 ep0 lc1 ep1 : List Int} {eligible : Int → Prop} {edges : Int → Int → Prop} {de inf : Int}
    (h : lowcost_parent_match_by g eligible edges lc0 ep0 inf)
    (hs : scan_one_directed_edge_update g s t w lc0 ep0 de lc1 ep1)
    (ht : Znth de t 0 ∈ g.graph_vertices) (hb : 0 ≤ de ∧ de < 2*graph_edge_count g)
    (hw : Znth de w 0 < inf) (hweight : weight g (de/2) = some (Znth de w 0)) :
    lowcost_parent_match_by g eligible (add_scanned_edge_for_vertex g s t edges de) lc1 ep1 inf := by
  have hlens := scan_one_directed_edge_update_lengths hs
  refine ⟨?_, ?_⟩
  · intro v hv
    rw [hlens.1, hlens.2]
    exact h.1 v hv
  · intro v hv hel
    have htarget := h.1 (Znth de t 0) ht
    have hvbounds := h.1 v hv
    have hm := h.2 v hv hel
    by_cases he : v = Znth de t 0
    · subst v
      rcases hs with ⟨hcut,hlt,rfl,rfl⟩ | ⟨hskip,rfl,rfl⟩
      · simp only [Znth_replace_Znth_Same 0 lc0 _ _ htarget.1, Znth_replace_Znth_Same 0 ep0 _ _ htarget.2]
        refine Or.inl ⟨de,rfl,(show de ≠ (-1 : Int) by omega),hb,hw,⟨Or.inr ⟨rfl,rfl,hcut⟩,?_⟩,hweight⟩
        intro e he
        rcases he with he | ⟨_,rfl,_⟩
        · rcases hm with ⟨old,_,_,_,_,hmin,hwold⟩ | ⟨hn,_⟩
          · apply Z_op_le_trans _ (some (Znth (Znth de t 0) lc0 0)) _
            · rw [hweight]; exact le_of_lt hlt
            · rw [← hwold]; exact hmin.2 e he
          · exact (hn e he).elim
        · exact Z_op_le_refl _
      · rcases hm with ⟨old,hp,hn,hbo,hlo,hmin,hwo⟩ | ⟨hn,hp,hlo⟩
        · refine Or.inl ⟨old,hp,hn,hbo,hlo,⟨Or.inl hmin.1,?_⟩,hwo⟩
          intro e he
          rcases he with he | ⟨_,rfl,hcut⟩
          · exact hmin.2 e he
          · rcases hskip with hnot | hge
            · exact (hnot hcut).elim
            · rw [hwo,hweight]; exact hge
        · refine Or.inr ⟨?_,hp,hlo⟩
          intro e he
          rcases he with he | ⟨_,rfl,hcut⟩
          · exact hn e he
          · rcases hskip with hnot | hge
            · exact hnot hcut
            · omega
    · have heq := scan_one_directed_edge_update_other_vertex hs htarget.1 htarget.2 hvbounds.1 hvbounds.2 he
      rw [heq.1,heq.2]
      rcases hm with ⟨old,hp,hn,hbo,hlo,hmin,hwo⟩ | ⟨hn,hp,hlo⟩
      · refine Or.inl ⟨old,hp,hn,hbo,hlo,⟨Or.inl hmin.1,?_⟩,hwo⟩
        intro e he'
        rcases he' with he' | ⟨he',_⟩
        · exact hmin.2 e he'
        · exact (he he').elim
      · refine Or.inr ⟨?_,hp,hlo⟩
        intro e he'
        rcases he' with he' | ⟨he',_⟩
        · exact hn e he'
        · exact he he'

theorem add_scanned_edges_for_vertex_spec (g : G) (s : St) (t : List Int)
    (edges : Int → Int → Prop) (scanned : List Int) (v e : Int) :
    add_scanned_edges_for_vertex g s t edges scanned v e ↔
      edges v e ∨ ∃de, de ∈ scanned ∧ v = Znth de t 0 ∧ e = de/2 ∧ is_cut_edge_to_vertex g s v e := by
  induction scanned generalizing edges with
  | nil => simp only [add_scanned_edges_for_vertex,List.not_mem_nil,false_and,exists_false,or_false]
  | cons a rest ih =>
    rw [add_scanned_edges_for_vertex,ih]
    simp only [add_scanned_edge_for_vertex,List.mem_cons]
    constructor
    · rintro ((hold | ⟨hv,he,hc⟩) | ⟨de,hd,hv,he,hc⟩)
      · exact Or.inl hold
      · exact Or.inr ⟨a,Or.inl rfl,hv,he,hc⟩
      · exact Or.inr ⟨de,Or.inr hd,hv,he,hc⟩
    · rintro (hold | ⟨de,hd,hv,he,hc⟩)
      · exact Or.inl (Or.inl hold)
      · rcases hd with rfl | hd
        · exact Or.inl (Or.inr ⟨hv,he,hc⟩)
        · exact Or.inr ⟨de,hd,hv,he,hc⟩

theorem scan_directed_edges_update_lowcost_parent_match_by {g : G} {s : St}
    {t w lc0 ep0 lc1 ep1 scanned : List Int} {eligible : Int → Prop} {edges : Int → Int → Prop} {inf : Int}
    (h : lowcost_parent_match_by g eligible edges lc0 ep0 inf)
    (hs : scan_directed_edges_update g s t w scanned lc0 ep0 lc1 ep1)
    (ht : ∀de, de ∈ scanned → Znth de t 0 ∈ g.graph_vertices)
    (hb : ∀de, de ∈ scanned → 0 ≤ de ∧ de < 2*graph_edge_count g)
    (hw : ∀de, de ∈ scanned → Znth de w 0 < inf)
    (hweight : ∀de, de ∈ scanned → weight g (de/2) = some (Znth de w 0)) :
    lowcost_parent_match_by g eligible (add_scanned_edges_for_vertex g s t edges scanned) lc1 ep1 inf := by
  induction hs generalizing edges with
  | nil => exact h
  | cons de rest lc0 ep0 lc1 ep1 lc2 ep2 hone hrest ih =>
    apply ih
    · exact scan_one_directed_edge_update_lowcost_parent_match_by h hone
        (ht de List.mem_cons_self) (hb de List.mem_cons_self)
        (hw de List.mem_cons_self) (hweight de List.mem_cons_self)
    · exact fun de hd => ht de (List.mem_cons_of_mem _ hd)
    · exact fun de hd => hb de (List.mem_cons_of_mem _ hd)
    · exact fun de hd => hw de (List.mem_cons_of_mem _ hd)
    · exact fun de hd => hweight de (List.mem_cons_of_mem _ hd)

theorem is_cut_edge_to_vertex_iff (g : G) (s : St) (v e : Int) :
    is_cut_edge_to_vertex g s v e ↔ ¬vvalid s.graph_in_state v ∧
      ∃u, vvalid s.graph_in_state u ∧ step_aux g e u v := by
  constructor
  · rintro ⟨hout,hend,u,w,hu,hw,hs⟩
    refine ⟨hout,u,hu,?_⟩
    have he : w=v := by
      rcases hs.2.2 with ⟨hue,hwe⟩ | ⟨hue,hwe⟩
      · rcases hend with he | he
        · exact (hout ((hue.trans he) ▸ hu)).elim
        · exact hwe.trans he
      · rcases hend with he | he
        · exact hwe.trans he
        · exact (hout ((hue.trans he) ▸ hu)).elim
    exact he ▸ hs
  · rintro ⟨hout,u,hu,hs⟩
    refine ⟨hout,?_,u,v,hu,hout,hs⟩
    rcases hs.2.2 with ⟨_,he⟩ | ⟨_,he⟩
    · exact Or.inr he.symm
    · exact Or.inl he.symm

theorem directed_edge_for_graph_step {n m e u v : Int} {f t w fn tn wn : List Int} {g : G}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hs : step_aux g e u v) :
    ∃de, de ∈ vertex_directed_edges g fn u ∧ Znth de tn 0 = v ∧ de/2 = e := by
  have he : e ∈ Zrange 0 m := by rw [← hg.2.1]; exact hs.1
  have hb := (In_Zrange 0 m e).mpr he
  have hm := array_graph_edge_count hg
  obtain ⟨hf,ht,hw,hf',ht',hw'⟩ := hd.2.2.2.2 e (by rw [hm]; exact hb)
  rcases hs.2.2 with ⟨hu,hv⟩ | ⟨hu,hv⟩
  · refine ⟨2*e,(vertex_directed_edges_In g fn u (2*e)).mpr ⟨by rw [hm]; omega, hf.trans hu.symm⟩,
      ht.trans hv.symm, by change (2*e : Int)/2 = e; omega⟩
  · refine ⟨2*e+1,(vertex_directed_edges_In g fn u (2*e+1)).mpr ⟨by rw [hm]; omega, hf'.trans hu.symm⟩,
      ht'.trans hv.symm, by change (2*e+1 : Int)/2 = e; omega⟩

theorem selected_parent_add_to_mst_cut_edges_match {n m : Int} {f t w fn tn wn ep : List Int}
    {g : G} {s sn : St} {idx v e : Int}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (ha : selected_parent_add_to_mst g s sn fn tn ep idx) (hv : ¬vvalid sn.graph_in_state v) :
    (is_cut_edge_to_vertex g s v e ∨
      ∃de, de ∈ vertex_directed_edges g fn idx ∧ v = Znth de tn 0 ∧ e=de/2 ∧
        is_cut_edge_to_vertex g sn v e) ↔ is_cut_edge_to_vertex g sn v e := by
  have hvo : ¬vvalid s.graph_in_state v := fun h => hv ((selected_parent_add_to_mst_vvalid ha).mpr (Or.inl h))
  constructor
  · rintro (hc | ⟨de,_,_,_,hc⟩)
    · obtain ⟨_,u,hu,hs⟩ := (is_cut_edge_to_vertex_iff g s v e).mp hc
      exact (is_cut_edge_to_vertex_iff g sn v e).mpr ⟨hv,u,
        (selected_parent_add_to_mst_vvalid ha).mpr (Or.inl hu),hs⟩
    · exact hc
  · intro hc
    obtain ⟨_,u,hu,hs⟩ := (is_cut_edge_to_vertex_iff g sn v e).mp hc
    rcases (selected_parent_add_to_mst_vvalid ha).mp hu with hu | hu
    · exact Or.inl ((is_cut_edge_to_vertex_iff g s v e).mpr ⟨hvo,u,hu,hs⟩)
    · subst u
      obtain ⟨de,hde,ht,he⟩ := directed_edge_for_graph_step hg hd hs
      exact Or.inr ⟨de,hde,ht.symm,he.symm,hc⟩

theorem initSt_cut_edges_match {n m src v e : Int} {f t w fn tn wn : List Int} {g : G}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn) :
    (False ∨ ∃de, de ∈ vertex_directed_edges g fn src ∧ v=Znth de tn 0 ∧ e=de/2 ∧
      is_cut_edge_to_vertex g (initSt g src) v e) ↔ is_cut_edge_to_vertex g (initSt g src) v e := by
  constructor
  · rintro (h | ⟨_,_,_,_,hc⟩)
    · exact h.elim
    · exact hc
  · intro hc
    obtain ⟨_,u,hu,hs⟩ := (is_cut_edge_to_vertex_iff g (initSt g src) v e).mp hc
    have hu := (initSt_vvalid g src u).mp hu
    subst u
    obtain ⟨de,hde,ht,he⟩ := directed_edge_for_graph_step hg hd hs
    exact Or.inr ⟨de,hde,ht.symm,he.symm,hc⟩

theorem init_lowcost_parent_match_by_empty {n m src inf : Int} {f t w : List Int} {g : G}
    (hg : array_graph n m f t w g) (hs : src ∈ g.graph_vertices) :
    lowcost_parent_match_by g (fun v => ¬vvalid (initSt g src).graph_in_state v) (fun _ _ => False)
      (replace_Znth src 0 (List.replicate n.toNat inf)) (List.replicate n.toNat (-1)) inf := by
  have hsrc := array_graph_vertex_range hg hs
  have hlen (x : Int) : Zlength (List.replicate n.toNat x) = n := by
    simp only [Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hg.2.2.1]
  refine ⟨?_, ?_⟩
  · intro v hv
    simp only [Zlength_replace_Znth,hlen]
    exact ⟨array_graph_vertex_range hg hv,array_graph_vertex_range hg hv⟩
  · intro v hv hout
    have hb := array_graph_vertex_range hg hv
    have hne : src ≠ v := by intro he; exact hout ((initSt_vvalid g src v).mpr he.symm)
    refine Or.inr ⟨fun _ h => h, ?_, ?_⟩
    · exact Znth_repeat_lt 0 n.toNat v (-1) (by simpa only [Int.ofNat_eq_coe,Int.toNat_of_nonneg hg.2.2.1] using hb)
    · rw [Znth_replace_Znth_Diff 0 _ src v 0 (by rw [hlen]; exact hsrc) (by rw [hlen]; exact hb) hne]
      exact Znth_repeat_lt 0 n.toNat v inf (by simpa only [Int.ofNat_eq_coe,Int.toNat_of_nonneg hg.2.2.1] using hb)

theorem scan_minIndex_adjacency_update_lowcost_parent_match_by {n m inf idx : Int}
    {f t w fn tn wn first link lc0 ep0 lc1 ep1 : List Int} {g : G} {s : St}
    {eligible : Int → Prop} {edges : Int → Int → Prop}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (ht : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hf : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (hw : ∀de, 0 ≤ de ∧ de < 2*graph_edge_count g → Znth de wn 0 < inf)
    (h : lowcost_parent_match_by g eligible edges lc0 ep0 inf)
    (hs : scan_minIndex_adjacency_update g s fn first link tn wn idx lc0 ep0 lc1 ep1) :
    lowcost_parent_match_by g eligible (fun v e => edges v e ∨
      ∃de, de ∈ vertex_directed_edges g fn idx ∧ v=Znth de tn 0 ∧ e=de/2 ∧ is_cut_edge_to_vertex g s v e)
      lc1 ep1 inf := by
  obtain ⟨scanned,_,hp,hscan⟩ := hs
  have hb (de : Int) (he : de ∈ scanned) : 0 ≤ de ∧ de < 2*graph_edge_count g :=
    ((vertex_directed_edges_In g fn idx de).mp (hp.mem_iff.mp he)).1
  have hn := scan_directed_edges_update_lowcost_parent_match_by h hscan
    (by
      intro de he
      apply array_graph_vertex_in hg
      apply directed_array_graph_to_range hg hd hf ht
      simpa only [array_graph_edge_count hg] using hb de he)
    hb (fun de he => hw de (hb de he)) (fun de he => directed_array_graph_weight hd (hb de he))
  apply lowcost_parent_match_by_iff hn (fun _ _ he => he)
  intro v e hv hel
  rw [add_scanned_edges_for_vertex_spec]
  simp only [hp.mem_iff]

theorem parent_edges_match_state_congr {g : G} {s : St} {src : Int} {ep ep' : List Int}
    (h : parent_edges_match_state g src s ep)
    (he : ∀v, v ∈ g.graph_vertices → vvalid s.graph_in_state v → Znth v ep' 0 = Znth v ep 0) :
    parent_edges_match_state g src s ep' := by
  refine ⟨h.1, ?_, ?_⟩
  · intro v hv hn hs
    rw [he v hv hs]
    exact h.2.1 v hv hn hs
  · intro e
    rw [h.2.2 e]
    constructor
    · rintro ⟨v,hv,hn,hs,hp⟩
      exact ⟨v,hv,hn,hs,by rw [he v hv hs]; exact hp⟩
    · rintro ⟨v,hv,hn,hs,hp⟩
      exact ⟨v,hv,hn,hs,by rw [he v hv hs] at hp; exact hp⟩

theorem Znth_replace_Znth_diff_nonneg (l : List Int) (i j x : Int)
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hne : i ≠ j) : Znth j (replace_Znth i x l) 0 = Znth j l 0 := by
  have aux (l : List Int) (a b : Nat) (hne : a ≠ b) :
      (replace_nth a l x).getD b 0 = l.getD b 0 := by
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

theorem scan_one_parent_edges_match_state {n m de src : Int} {f t w tn wn lc0 ep0 lc1 ep1 : List Int}
    {g : G} {s : St} (hg : array_graph n m f t w g)
    (ht : 0 ≤ Znth de tn 0) (hp : parent_edges_match_state g src s ep0)
    (hs : scan_one_directed_edge_update g s tn wn lc0 ep0 de lc1 ep1) :
    parent_edges_match_state g src s ep1 := by
  apply parent_edges_match_state_congr hp
  intro v hv hvs
  rcases hs with ⟨hcut,_,rfl,rfl⟩ | ⟨_,rfl,rfl⟩
  · exact Znth_replace_Znth_diff_nonneg ep0 _ v _ ht (array_graph_vertex_range hg hv).1
      (fun he => hcut.1 (he ▸ hvs))
  · rfl

theorem scan_after_add_lowcost {n m inf idx : Int} {f t w fn tn wn first link lc0 ep0 lc1 ep1 : List Int}
    {g : G} {s sn : St} (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hf : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hw : ∀de, 0 ≤ de ∧ de < 2*graph_edge_count g → Znth de wn 0 < inf)
    (hl : lowcost_parent_match g s lc0 ep0 inf)
    (ha : selected_parent_add_to_mst g s sn fn tn ep0 idx)
    (hs : scan_minIndex_adjacency_update g sn fn first link tn wn idx lc0 ep0 lc1 ep1) :
    lowcost_parent_match g sn lc1 ep1 inf := by
  have hold : lowcost_parent_match_by g (fun v => ¬vvalid s.graph_in_state v)
      (is_cut_edge_to_vertex g s) lc0 ep0 inf := hl
  have hrestricted : lowcost_parent_match_by g (fun v => ¬vvalid sn.graph_in_state v)
      (is_cut_edge_to_vertex g s) lc0 ep0 inf := by
    apply lowcost_parent_match_by_iff hold
    · intro v hv hout hin
      exact hout ((selected_parent_add_to_mst_vvalid ha).mpr (Or.inl hin))
    · intro v e hv he; rfl
  have hout := scan_minIndex_adjacency_update_lowcost_parent_match_by hg hd ht hf hw hrestricted hs
  exact lowcost_parent_match_by_iff hout (fun _ _ h => h)
    (fun v e _ hv => selected_parent_add_to_mst_cut_edges_match hg hd ha hv)

theorem scan_init_lowcost {n m inf src : Int} {f t w fn tn wn first link lc1 ep1 : List Int}
    {g : G} (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn)
    (hsrc : src ∈ g.graph_vertices)
    (hf : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hw : ∀de, 0 ≤ de ∧ de < 2*graph_edge_count g → Znth de wn 0 < inf)
    (hs : scan_minIndex_adjacency_update g (initSt g src) fn first link tn wn src
      (replace_Znth src 0 (List.replicate n.toNat inf)) (List.replicate n.toNat (-1)) lc1 ep1) :
    lowcost_parent_match g (initSt g src) lc1 ep1 inf := by
  have hout := scan_minIndex_adjacency_update_lowcost_parent_match_by hg hd ht hf hw
    (init_lowcost_parent_match_by_empty hg hsrc) hs
  exact lowcost_parent_match_by_iff hout (fun _ _ h => h) (fun _ _ _ _ => initSt_cut_edges_match hg hd)

theorem selected_parent_add_to_mst_parent_edges_match {g : G} {s sn : St} {src idx : Int} {f t ep : List Int}
    (h : parent_edges_match_state g src s ep) (hidx : idx ∈ g.graph_vertices)
    (hb : 0 ≤ Znth idx ep 0 ∧ Znth idx ep 0 < 2*graph_edge_count g)
    (ha : selected_parent_add_to_mst g s sn f t ep idx) : parent_edges_match_state g src sn ep := by
  have hv (x : Int) := selected_parent_add_to_mst_vvalid (x := x) ha
  obtain ⟨u,v,⟨rfl,hu,hout,hs⟩,hadd⟩ := ha
  have hne : v ≠ src := fun he => hout (he ▸ h.1)
  refine ⟨(hv _).mpr (Or.inl h.1), ?_, ?_⟩
  · intro x hx hn hxs
    rcases (hv _).mp hxs with ho | rfl
    · exact h.2.1 x hx hn ho
    · exact hb
  · intro e
    rw [hadd.addEdge_evalid]
    constructor
    · rintro (he | he)
      · obtain ⟨x,hx,hn,hs,he⟩ := (h.2.2 e).mp he
        exact ⟨x,hx,hn,(hv _).mpr (Or.inl hs),he⟩
      · exact ⟨v,hidx,hne,(hv _).mpr (Or.inr rfl),he⟩
    · rintro ⟨x,hx,hn,hs,he⟩
      rcases (hv _).mp hs with hs | rfl
      · exact Or.inl ((h.2.2 e).mpr ⟨x,hx,hn,hs,he⟩)
      · exact Or.inr he

theorem unfinished_connected_state_has_candidate_vertex_by_count {n m inf : Int}
    {f t w cost ep : List Int} {g : G} {s : St} (hm : array_graph n m f t w g)
    (hconn : connected g) (hg : growing_subgraph_state g s) (hinh : ∃x,vvalid s.graph_in_state x)
    (hcount : state_vertex_count s < n) (hl : lowcost_parent_match g s cost ep inf) :
    candidate_vertex_exists_in_range n g s cost ep inf := by
  classical
  by_contra hno
  have hclosed : ∀u v, vvalid s.graph_in_state u → step g u v → vvalid s.graph_in_state v := by
    intro u v hu hs
    by_contra hv
    obtain ⟨e,he⟩ := hs
    obtain ⟨w,hw,hcan,_⟩ := cut_edges_covered_by_candidates hm hl ⟨u,v,hu,hv,he⟩
    exact hno ⟨w,hw,hcan⟩
  obtain ⟨src,hsrc⟩ := hinh
  have hall : ∀v,vvalid g v → vvalid s.graph_in_state v := by
    intro v hv
    have hr := hconn src v (hg.2.2.subgraph2_vertex src hsrc) hv
    change clos_refl_trans (step g) src v at hr
    induction hr using clos_refl_trans_induction_1n with
    | hrefl x => exact hsrc
    | hstep x y z hxy hr ih => exact ih (hclosed x y hsrc hxy) hv
  have hp : (bijective_listV s.graph_in_state).Perm (Zrange 0 n) := by
    apply (List.perm_ext_iff_of_nodup (bijective_listV_NoDup _ hg.1) (NoDup_Zrange 0 n)).mpr
    intro v
    constructor
    · intro hv
      have hvg := hg.2.2.subgraph2_vertex v ((bijective_vertices _ hg.1 v).mp hv)
      rwa [← hm.1]
    · intro hv
      apply (bijective_vertices _ hg.1 v).mpr
      apply hall v
      change v ∈ g.graph_vertices
      rwa [hm.1]
  have he : state_vertex_count s = n := by
    change Zlength (bijective_listV s.graph_in_state) = n
    rw [Zlength,hp.length_eq]
    exact range_length n hm.2.2.1
  omega

open MonadLib.StateRelMonad

theorem range_iter_unfold_concrete {S A : Type} (lo hi : Int) (body : Int → A → program S A) (a : A) :
    Sets.equiv (range_iter lo hi body a)
      (range_iter_f hi body (fun p => range_iter p.1 hi body p.2) (lo,a)) := by
  have h := Rec_unfold (range_iter_f hi body)
  exact h (by unfold range_iter_f; state_mono_cont_auto) (lo,a)

theorem array_graph_bijective_vertex_count {n m : Int} {f t w : List Int} {g : G}
    (hg : gvalid g) (hm : array_graph n m f t w g) : Zlength (bijective_listV g) = n := by
  have hp : (bijective_listV g).Perm (Zrange 0 n) := by
    apply (List.perm_ext_iff_of_nodup (bijective_listV_NoDup g hg) (NoDup_Zrange 0 n)).mpr
    intro v
    rw [← hm.1]
    exact bijective_vertices g hg v
  rw [Zlength,hp.length_eq]
  exact range_length n hm.2.2.1

theorem selected_parent_Prim_body_rel {g : G} {s sn : St} {f t ep : List Int} {idx : Int}
    (hm : selected_parent_edge_is_min_cut_edge g s ep idx)
    (ha : selected_parent_add_to_mst g s sn f t ep idx) : Prim_body g s () sn := by
  obtain ⟨u,v,hp,ha⟩ := ha
  exact ⟨Znth idx ep 0 / 2,s,⟨hm,rfl⟩,(u,v),s,⟨hp.2,rfl⟩,ha⟩

theorem selected_parent_prim2_loop_step {n m i idx : Int} {f t w fn tn ep : List Int}
    {g : G} {s sn : St} {X : Unit → St → Prop} (hg : gvalid g) (hm : array_graph n m f t w g)
    (hi : 1 ≤ i) (hin : i < n) (hs : safeExec (prim_state_is s) (Prim2_loop g (i-1)) X)
    (hmin : selected_parent_edge_is_min_cut_edge g s ep idx)
    (ha : selected_parent_add_to_mst g s sn fn tn ep idx) : safeExec (prim_state_is sn) (Prim2_loop g i) X := by
  have hcount := array_graph_bijective_vertex_count hg hm
  obtain ⟨s0,hs0,hsafe⟩ := hs
  change s0=s at hs0
  subst s0
  refine ⟨sn,rfl,?_⟩
  intro r t1 htail
  apply hsafe r t1
  apply (range_iter_unfold_concrete (i-1) (Zlength (bijective_listV g)-1) (fun _ _ => Prim_body g) () s r t1).mpr
  refine Or.inl ⟨(),s,⟨by omega,rfl⟩,(),sn,selected_parent_Prim_body_rel hmin ha,?_⟩
  simpa only [Int.sub_add_cancel] using htail

theorem Prim2_loop_finish {n m i : Int} {f t w : List Int} {g : G} {s : St} {X : Unit → St → Prop}
    (hg : gvalid g) (hm : array_graph n m f t w g) (hi : n ≤ i) (hin : i ≤ n)
    (hs : safeExec (prim_state_is s) (Prim2_loop g (i-1)) X) :
    safeExec (prim_state_is s) (MonadLib.StateRelMonad.ret ()) X := by
  have hcount := array_graph_bijective_vertex_count hg hm
  obtain ⟨s0,hs0,hsafe⟩ := hs
  change s0=s at hs0
  subst s0
  refine ⟨s,rfl,?_⟩
  intro r t hr
  apply hsafe r t
  apply (range_iter_unfold_concrete (i-1) (Zlength (bijective_listV g)-1) (fun _ _ => Prim_body g) () s r t).mpr
  exact Or.inr ⟨(),s,⟨by omega,rfl⟩,hr⟩

theorem init_visited_matches {n m src : Int} {f t w : List Int} {g : G}
    (hg : array_graph n m f t w g) (hs : src ∈ g.graph_vertices) :
    visited_matches_state g (initSt g src) (replace_Znth src 1 (List.replicate n.toNat 0)) := by
  intro v hv
  have hb := array_graph_vertex_range hg hv
  have hsrc := array_graph_vertex_range hg hs
  have hlen : Zlength (List.replicate n.toNat (0 : Int)) = n := by
    simp only [Zlength,List.length_replicate,Int.ofNat_eq_coe,Int.toNat_of_nonneg hg.2.2.1]
  rw [initSt_vvalid]
  by_cases he : v=src
  · subst v
    rw [Znth_replace_Znth_Same 0 _ src 1 (by rw [hlen]; exact hsrc)]
    exact ⟨fun _ => rfl, fun _ => by omega⟩
  · rw [Znth_replace_Znth_Diff 0 _ src v 1 (by rw [hlen]; exact hsrc) (by rw [hlen]; exact hb) (Ne.symm he)]
    have hz : Znth v (List.replicate n.toNat (0 : Int)) 0 = 0 := Znth_repeat 0 _ _
    rw [hz]
    exact ⟨fun h => (h rfl).elim, fun h => (he h).elim⟩

theorem selected_state_after_add_properties {g : G} {src i n idx : Int} {s sn : St}
    {f t ep lc visited : List Int} (henv : PrimEnv g src)
    (h : selected_state_after_add g src i n s sn f t ep lc visited idx) :
    growing_subgraph_state g sn ∧ visited_matches_state g sn (replace_Znth idx 1 visited) := by
  rcases h with ⟨_,_,hinit,_,_,_,hvis⟩ | ⟨_,hg,_,_,_,u,v,_,ha,hvis⟩
  · change sn = initSt g src at hinit
    subst sn
    exact ⟨initSt_growing_subgraph_state henv,hvis⟩
  · exact ⟨selected_parent_add_to_mst_growing hg ha,hvis⟩

theorem selected_state_after_add_minIndex_vvalid {g : G} {src i n idx : Int} {s sn : St}
    {f t ep lc visited : List Int}
    (h : selected_state_after_add g src i n s sn f t ep lc visited idx) : vvalid sn.graph_in_state idx := by
  rcases h with ⟨_,hidx,hinit,_,_,_,_⟩ | ⟨_,_,_,_,_,u,v,_,ha,_⟩
  · change sn = initSt g src at hinit
    rw [hinit,initSt_vvalid]
    exact hidx
  · exact selected_parent_add_to_mst_minIndex_vvalid ha

theorem scan_selected_state_lowcost {n m src i idx : Int}
    {f t w fn tn wn first link lc0 ep0 visited lc1 ep1 : List Int} {g : G} {s sn : St}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn) (henv : PrimEnv g src)
    (hf : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e f 0 ∧ Znth e f 0 < n)
    (ht : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e t 0 ∧ Znth e t 0 < n)
    (hw : ∀e, 0 ≤ e ∧ e < m → 0 ≤ Znth e w 0 ∧ Znth e w 0 < 1000000000)
    (ha : selected_state_after_add g src i n s sn fn tn ep0 lc0 visited idx)
    (hs : scan_minIndex_adjacency_update g sn fn first link tn wn idx lc0 ep0 lc1 ep1) :
    lowcost_parent_match g sn lc1 ep1 1000000000 := by
  have hweight (de : Int) (hb : 0 ≤ de ∧ de < 2*graph_edge_count g) : Znth de wn 0 < 1000000000 := by
    apply (directed_array_graph_weight_range hg hd hw _).2
    simpa only [array_graph_edge_count hg] using hb
  rcases ha with ⟨_,rfl,hinit,rfl,rfl,_,_⟩ | ⟨_,_,_,hl,_,u,v,_,hadd,_⟩
  · change sn = initSt g idx at hinit
    subst sn
    exact scan_init_lowcost hg hd henv.prim_src_valid hf ht hweight hs
  · exact scan_after_add_lowcost hg hd hf ht hweight hl hadd hs

theorem current_scan_cut_of_unvisited {n m src i idx de : Int}
    {f t w fn tn wn first link lc0 ep0 visited lc1 ep1 : List Int} {g : G} {s sn : St}
    (hg : array_graph n m f t w g) (hd : directed_array_graph g fn tn wn) (henv : PrimEnv g src)
    (ha : selected_state_after_add g src i n s sn fn tn ep0 lc0 visited idx)
    (hs : scan_minIndex_adjacency_prefix_update g sn fn first link tn wn idx de lc0 ep0 lc1 ep1)
    (hne : de ≠ -1) (hz : Znth (Znth de tn 0) (replace_Znth idx 1 visited) 0 = 0) :
    is_cut_edge_to_vertex g sn (Znth de tn 0) (de/2) := by
  have hm := (vertex_directed_edges_In g fn idx de).mp (scan_minIndex_adjacency_prefix_current_in hne hs)
  have he := array_graph_directed_edge_valid hg (by simpa only [array_graph_edge_count hg] using hm.1)
  have hstep := directed_array_graph_step hd henv.prim_graph_valid hm.1 he
  have htarget := step_vvalid2 g _ _ _ hstep
  have hv := (selected_state_after_add_properties henv ha).2
  apply (is_cut_edge_to_vertex_iff g sn _ _).mpr
  refine ⟨fun hin => ((hv _ htarget).mpr hin) hz,idx,selected_state_after_add_minIndex_vvalid ha,?_⟩
  rwa [hm.2] at hstep

theorem completed_growing_subgraph_vvalid {n m v : Int} {f t w : List Int} {g : G} {s : St}
    (hm : array_graph n m f t w g) (hg : growing_subgraph_state g s)
    (hc : state_vertex_count s = n) (hv : v ∈ g.graph_vertices) : vvalid s.graph_in_state v := by
  have hs : (bijective_listV s.graph_in_state) ⊆ Zrange 0 n := by
    intro x hx
    rw [← hm.1]
    exact hg.2.2.subgraph2_vertex x ((bijective_vertices _ hg.1 x).mp hx)
  have hp : (bijective_listV s.graph_in_state).Perm (Zrange 0 n) := by
    apply (List.subperm_of_subset (bijective_listV_NoDup _ hg.1) hs).perm_of_length_le
    have hr := range_length n hm.2.2.1
    change Zlength (bijective_listV s.graph_in_state) = n at hc
    exact Nat.le_of_eq (Int.ofNat.inj (hc.trans hr.symm)).symm
  apply (bijective_vertices _ hg.1 v).mp
  apply hp.mem_iff.mpr
  rwa [← hm.1]

theorem parent_edges_match_state_all_range {n m : Int} {f t w ep : List Int} {g : G} {s : St}
    (hm : array_graph n m f t w g) (hg : growing_subgraph_state g s)
    (hc : state_vertex_count s = n) (hp : parent_edges_match_state g 0 s ep) :
    ∀v, 1 ≤ v ∧ v < n → 0 ≤ Znth v ep 0 ∧ Znth v ep 0 < 2*m := by
  intro v hv
  have hvg := array_graph_vertex_in hm (by omega : 0 ≤ v ∧ v < n)
  have hvs := completed_growing_subgraph_vvalid hm hg hc hvg
  have hb := hp.2.1 v hvg (by change v ≠ (0 : Int); omega) hvs
  simpa only [array_graph_edge_count hm] using hb

theorem result_prefix_empty (n : Int) (g rg : G) (ep f t w : List Int) (hn : 1 ≤ n) :
    prim_result_graph_matches_array_prefix n 0 [] [] [] g rg ep f t w := by
  refine ⟨⟨le_refl 0,by omega⟩,rfl,rfl,rfl,?_⟩
  intro k hk
  have hb := (In_Zrange 0 0 k).mpr hk
  omega

theorem subgraph_restore_step {g rg : G} {e u v : Int} (hg : gvalid g) (hr : gvalid rg)
    (hsub : subgraph2 rg g) (he : evalid rg e) (hs : step_aux g e u v) : step_aux rg e u v := by
  obtain ⟨x,y,hxy⟩ := hr e he
  have hxyg := hsub.subgraph2_step_aux x y e hxy
  rcases step_aux_unique_undirected g e u v x y hg hs hxyg with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact hxy
  · exact step_sym rg e _ _ hxy

theorem Znth_snoc (l : List Int) (a : Int) : Znth (Zlength l) (l++[a]) 0 = a := by
  rw [app_Znth2 0 l [a] (Zlength l) (le_refl _),Int.sub_self]
  rfl

theorem result_prefix_snoc {n m i : Int} {f t w fn tn wn ep rf rt rw : List Int} {g : G} {s : St}
    (hm : array_graph n m f t w g) (henv : gvalid g)
    (hg : growing_subgraph_state g s) (hc : state_vertex_count s = n)
    (hd : directed_array_graph g fn tn wn) (hp : parent_edges_match_state g 0 s ep)
    (hi : 1 ≤ i ∧ i < n)
    (hpre : prim_result_graph_matches_array_prefix n (i-1) rf rt rw g s.graph_in_state ep fn tn wn) :
    prim_result_graph_matches_array_prefix n i
      (rf ++ [Znth (Znth i ep 0) fn 0]) (rt ++ [Znth (Znth i ep 0) tn 0])
      (rw ++ [Znth (Znth i ep 0) wn 0]) g s.graph_in_state ep fn tn wn := by
  obtain ⟨hb,hf,ht,hw,hdata⟩ := hpre
  have hvi := array_graph_vertex_in hm (by omega : 0 ≤ i ∧ i < n)
  have hvs := completed_growing_subgraph_vvalid hm hg hc hvi
  have hbound := hp.2.1 i hvi (by change i ≠ (0 : Int); omega) hvs
  have hed : evalid s.graph_in_state (Znth i ep 0 / 2) :=
    (hp.2.2 _).mpr ⟨i,hvi,by change i ≠ (0 : Int); omega,hvs,rfl⟩
  have hbound' : 0 ≤ Znth i ep 0 ∧ Znth i ep 0 < 2*graph_edge_count g := hbound
  have hstep := subgraph_restore_step henv hg.1 hg.2.2 hed
    (directed_array_graph_step hd henv hbound' (array_graph_directed_edge_valid hm (by rwa [array_graph_edge_count hm] at hbound')))
  have hweight := directed_array_graph_weight hd hbound'
  refine ⟨⟨by omega,by omega⟩,?_,?_,?_,?_⟩
  · simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  · simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  · simp only [Zlength_app,Zlength_cons,Zlength_nil]; omega
  · intro k hk
    have hkb := (In_Zrange 0 i k).mpr hk
    by_cases hki : k < i-1
    · have ho := hdata k ((In_Zrange 0 (i-1) k).mp (by omega))
      dsimp only
      simp (disch := omega) only [Znth_append_left]
      exact ho
    · have hki : k=i-1 := by omega
      subst k
      dsimp only
      rw [Int.sub_add_cancel,← hf,Znth_snoc]
      rw [hf,← ht,Znth_snoc]
      rw [ht,← hw,Znth_snoc]
      exact ⟨hed,hstep,hweight,rfl,rfl,rfl⟩

theorem result_full_of_prefix {n m : Int} {f t w fn tn wn ep rf rt rw : List Int} {g : G} {s : St}
    (hm : array_graph n m f t w g) (hg : growing_subgraph_state g s) (hc : state_vertex_count s = n)
    (hp : parent_edges_match_state g 0 s ep)
    (hpre : prim_result_graph_matches_array_prefix n (n-1) rf rt rw g s.graph_in_state ep fn tn wn) :
    prim_result_graph_matches_array n rf rt rw g s.graph_in_state := by
  refine ⟨hm.2.2.1,?_,hpre.2.1,hpre.2.2.1,hpre.2.2.2.1,?_,?_⟩
  · intro v hv
    apply completed_growing_subgraph_vvalid hm hg hc
    rwa [hm.1]
  · intro i hi
    have hd := hpre.2.2.2.2 i hi
    exact ⟨Znth (i+1) ep 0 / 2,hd.1,hd.2.1,hd.2.2.1⟩
  · intro e he
    obtain ⟨v,hv,hne,hvs,heq⟩ := (hp.2.2 e).mp he
    have hb := array_graph_vertex_range hm hv
    change Int at v
    have hne' : v ≠ (0 : Int) := hne
    have hi : v-1 ∈ Zrange 0 (n-1) := (In_Zrange _ _ _).mp
      (show (0 : Int) ≤ v-1 ∧ v-1 < n-1 by omega)
    have hd := hpre.2.2.2.2 (v-1) hi
    dsimp only at hd
    rw [Int.sub_add_cancel] at hd
    exact ⟨v-1,hi,heq ▸ hd.2.1,heq ▸ hd.2.2.1⟩

end SimpleC.EE.LLM_bench.Algorithms.Prim.prim_forward_star_lib
