import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_heap_arrays
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section

def ItemSwap (items:List (Int×Int)) (root child:Int) :=
  replace_Znth child (Znth root items (0,0)) (replace_Znth root (Znth child items (0,0)) items)

theorem heap_swap_except {items:List (Int×Int)} {start root hi child:Int}
    (hr:0≤start ∧ start≤root) (hrhi:root≤hi) (hhi:hi<Zlength items)
    (hshape:child=2*root+1 ∨ child=2*root+2) (hchi:child≤hi)
    (hleft:2*root+1≤hi → ItemLe (Znth (2*root+1) items (0,0)) (Znth child items (0,0)))
    (hright:2*root+2≤hi → ItemLe (Znth (2*root+2) items (0,0)) (Znth child items (0,0)))
    (hrise:ItemLe (Znth root items (0,0)) (Znth child items (0,0)))
    (heap:∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → (k-1)/2≠root →
      ItemLe (Znth k items (0,0)) (Znth ((k-1)/2) items (0,0)))
    (henter:1≤root → start≤(root-1)/2 → ItemLe (Znth child items (0,0)) (Znth ((root-1)/2) items (0,0))) :
    ∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → (k-1)/2≠child →
      ItemLe (Znth k (ItemSwap items root child) (0,0)) (Znth ((k-1)/2) (ItemSwap items root child) (0,0)) := by
  intro k hk hstart hnot
  have hcp:=(child_parent (by omega) hshape).1
  have hrc:root<child:=by omega
  have hp:=parent_bounds hk.1
  have hroot:0≤root ∧ root<Zlength items:=by omega
  have hchild:0≤child ∧ child<Zlength items:=by omega
  unfold ItemSwap
  rw [swap_read items (0,0) hroot hchild (q:=k) (by omega),
    swap_read items (0,0) hroot hchild (q:=(k-1)/2) (by omega),if_neg hnot]
  by_cases hpr:(k-1)/2=root
  · rw [if_pos hpr]
    by_cases hkc:k=child
    · rw [if_pos hkc]; exact hrise
    · rw [if_neg hkc,if_neg (by omega)]
      have hks:=parent_children hk.1
      rw [hpr] at hks
      rcases hks with rfl | rfl
      · exact hleft hk.2
      · exact hright hk.2
  · rw [if_neg hpr]
    have hkc:k≠child:=by intro he; subst k; exact hpr hcp
    rw [if_neg hkc]
    by_cases hkr:k=root
    · rw [if_pos hkr]
      subst k
      exact henter hk.1 hstart
    · rw [if_neg hkr]
      exact heap k hk hstart hpr

theorem heap_swap_descendant {items:List (Int×Int)} {start root hi child descendant:Int}
    (hr:0≤start ∧ start≤root) (hrhi:root≤hi) (hhi:hi<Zlength items)
    (hshape:child=2*root+1 ∨ child=2*root+2) (hchi:child≤hi)
    (heap:∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → (k-1)/2≠root →
      ItemLe (Znth k items (0,0)) (Znth ((k-1)/2) items (0,0)))
    (hdshape:descendant=2*child+1 ∨ descendant=2*child+2) (hdhi:descendant≤hi) :
    ItemLe (Znth descendant (ItemSwap items root child) (0,0))
      (Znth ((child-1)/2) (ItemSwap items root child) (0,0)) := by
  have hcp:=(child_parent (by omega) hshape).1
  have hdp:=(child_parent (by omega) hdshape).1
  have hedge:=heap descendant ⟨by omega,hdhi⟩ (by omega) (by omega)
  rw [hdp] at hedge
  unfold ItemSwap
  rw [hcp,swap_read items (0,0) (i:=root) (j:=child) (q:=descendant) (by omega) (by omega) (by omega),
    swap_read items (0,0) (i:=root) (j:=child) (q:=root) (by omega) (by omega) (by omega),
    if_neg (show descendant≠child by omega),if_neg (show descendant≠root by omega),
    if_neg (show root≠child by omega),if_pos rfl]
  exact hedge

theorem heap_selected_stop {items:List (Int×Int)} {start root hi child:Int}
    (hr:0≤start ∧ start≤root) (hshape:child=2*root+1 ∨ child=2*root+2)
    (hleft:2*root+1≤hi → ItemLe (Znth (2*root+1) items (0,0)) (Znth child items (0,0)))
    (hright:2*root+2≤hi → ItemLe (Znth (2*root+2) items (0,0)) (Znth child items (0,0)))
    (hstop:ItemLe (Znth child items (0,0)) (Znth root items (0,0)))
    (heap:∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → (k-1)/2≠root →
      ItemLe (Znth k items (0,0)) (Znth ((k-1)/2) items (0,0))) :
    ∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → ItemLe (Znth k items (0,0)) (Znth ((k-1)/2) items (0,0)) := by
  intro k hk hs
  by_cases he:(k-1)/2=root
  · rw [he]
    have hc:=parent_children hk.1
    rw [he] at hc
    rcases hc with rfl | rfl
    · exact item_le_trans (hleft hk.2) hstop
    · exact item_le_trans (hright hk.2) hstop
  · exact heap k hk hs he

theorem heap_leaf_stop {items:List (Int×Int)} {start root hi:Int} (hleaf:hi<2*root+1)
    (heap:∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → (k-1)/2≠root →
      ItemLe (Znth k items (0,0)) (Znth ((k-1)/2) items (0,0))) :
    ∀k,1≤k ∧ k≤hi → start≤(k-1)/2 → ItemLe (Znth k items (0,0)) (Znth ((k-1)/2) items (0,0)) := by
  intro k hk hs
  exact heap k hk hs (by omega)
end
end CF09P063
