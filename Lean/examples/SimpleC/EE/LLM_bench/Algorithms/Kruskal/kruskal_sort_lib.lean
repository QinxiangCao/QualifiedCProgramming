import SimpleC.EE.LLM_bench.Algorithms.Kruskal.kruskal_union_find_lib
import SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib

set_option maxHeartbeats 2000000
namespace KruskalUnionFind
open AUXLib
noncomputable section

def swap (l : List Int) (i j d : Int) : List Int :=
  replace_Znth j (Znth i l d) (replace_Znth i (Znth j l d) l)

theorem swap_length (l : List Int) (i j d : Int) : Zlength (swap l i j d) = Zlength l := by
  simp only [swap, Zlength_replace_Znth]

theorem swap_lookup (l : List Int) (i j k d : Int)
    (hi : 0 ≤ i ∧ i < Zlength l) (hj : 0 ≤ j ∧ j < Zlength l)
    (hk : 0 ≤ k ∧ k < Zlength l) :
    Znth k (swap l i j d) d = Znth (if k=i then j else if k=j then i else k) l d := by
  by_cases hij : i=j
  · subst j
    simp only [swap, replace_Znth_Znth]
    split <;> simp_all only [ite_true, ite_false]
  · have hs := SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.Znth_swap_Znth l i j d hi hj hij
    by_cases hki : k=i
    · subst k; simpa only [ite_true] using hs.1
    · by_cases hkj : k=j
      · subst k; simpa only [if_neg hki, ite_true] using hs.2.1
      · simpa only [if_neg hki, if_neg hkj] using hs.2.2 k hk hki hkj

theorem swap_permutation (l : List Int) (i j d : Int)
    (hi : 0 ≤ i ∧ i < Zlength l) (hj : 0 ≤ j ∧ j < Zlength l) : List.Perm (swap l i j d) l :=
  (SimpleC.EE.LLM_bench.Data_structures.priority_queue_index.priority_queue_index_lib.permutation_swap_Znth l i j d hi hj).symm

theorem edge_arrays_ordered_swap (m : Int) (ou ov ow eu ev ew order : List Int) (i j : Int)
    (ho : edge_arrays_ordered_by m ou ov ow eu ev ew order)
    (hi : 0 ≤ i ∧ i < m) (hj : 0 ≤ j ∧ j < m) :
    edge_arrays_ordered_by m ou ov ow (swap eu i j 0) (swap ev i j 0)
      (swap ew i j 0) (swap order i j (-1)) := by
  rcases ho with ⟨hou,hov,how,hu,hv,hw,he,hperm,hmap⟩
  refine ⟨hou,hov,how,(swap_length ..).trans hu,(swap_length ..).trans hv,
    (swap_length ..).trans hw,(swap_length ..).trans he,
    (swap_permutation order i j (-1) (by omega) (by omega)).trans hperm,?_⟩
  intro k hk
  dsimp only
  rw [swap_lookup order i j k (-1) (by omega) (by omega) (by omega),
    swap_lookup eu i j k 0 (by omega) (by omega) (by omega),
    swap_lookup ev i j k 0 (by omega) (by omega) (by omega),
    swap_lookup ew i j k 0 (by omega) (by omega) (by omega)]
  apply hmap
  split <;> first | assumption | (split <;> assumption)

theorem partition_scan_swap (w : List Int) (left right pivot i j : Int)
    (hl : 0 ≤ left) (hij : left ≤ i ∧ i ≤ j) (hjr : j < right) (hr : right < Zlength w)
    (hj : Znth j w 0 < pivot) (hp : Znth right w 0 = pivot)
    (hlo : ∀ k, left ≤ k ∧ k < i → Znth k w 0 < pivot)
    (hhi : ∀ k, i ≤ k ∧ k < j → pivot ≤ Znth k w 0) :
    (∀ k, left ≤ k ∧ k < i+1 → Znth k (swap w i j 0) 0 < pivot) ∧
    (∀ k, i+1 ≤ k ∧ k < j+1 → pivot ≤ Znth k (swap w i j 0) 0) ∧
    Znth right (swap w i j 0) 0 = pivot := by
  have lookup := swap_lookup w i j
  refine ⟨?_,?_,?_⟩
  · intro k hk
    rw [lookup k 0 (by omega) (by omega) (by omega)]
    by_cases hki : k=i
    · simpa only [if_pos hki] using hj
    · rw [if_neg hki, if_neg (by omega : k≠j)]
      exact hlo k (by omega)
  · intro k hk
    rw [lookup k 0 (by omega) (by omega) (by omega),if_neg (by omega : k≠i)]
    by_cases hkj : k=j
    · rw [if_pos hkj]; exact hhi i (by omega)
    · rw [if_neg hkj]; exact hhi k (by omega)
  · rw [lookup right 0 (by omega) (by omega) (by omega),
      if_neg (by omega : right≠i),if_neg (by omega : right≠j)]
    exact hp

theorem partition_scan_step (w : List Int) (pivot i j : Int)
    (hj : pivot ≤ Znth j w 0)
    (hband : ∀ k, i ≤ k ∧ k < j → pivot ≤ Znth k w 0) :
    ∀ k, i ≤ k ∧ k < j+1 → pivot ≤ Znth k w 0 := by
  intro k hk
  by_cases h : k=j
  · simpa only [h] using hj
  · exact hband k (by omega)

theorem partition_finish_swap (w : List Int) (left right pivot i : Int)
    (hl : 0 ≤ left) (hi : left ≤ i ∧ i ≤ right) (hr : right < Zlength w)
    (hp : Znth right w 0 = pivot)
    (hlo : ∀ k, left ≤ k ∧ k < i → Znth k w 0 < pivot)
    (hhi : ∀ k, i ≤ k ∧ k < right → pivot ≤ Znth k w 0) :
    edge_arrays_partitioned_by_weight_at (swap w i right 0) left right i := by
  have lookup := swap_lookup w i right
  have hpi : Znth i (swap w i right 0) 0 = pivot := by
    rw [lookup i 0 (by omega) (by omega) (by omega),if_pos rfl,hp]
  refine ⟨hi,?_,?_⟩
  · intro k hk
    rw [hpi,lookup k 0 (by omega) (by omega) (by omega),
      if_neg (by omega : k≠i),if_neg (by omega : k≠right)]
    exact hlo k hk
  · intro k hk
    rw [hpi,lookup k 0 (by omega) (by omega) (by omega),if_neg (by omega : k≠i)]
    by_cases h : k=right
    · rw [if_pos h]; exact hhi i (by omega)
    · rw [if_neg h]; exact hhi k (by omega)

theorem range_sorted_vacuous (w : List Int) (left right : Int) (h : right ≤ left) :
    edge_arrays_range_sorted_by_weight w left right := by
  intro i j hij hj; omega

theorem sorted_full_range (w order : List Int) (n : Int) (hn : Zlength order=n)
    (hs : edge_arrays_range_sorted_by_weight w 0 (n-1)) : edge_arrays_sorted_by_weight w order := by
  intro i j hij hj
  exact hs i j hij (by omega)
end
end KruskalUnionFind
