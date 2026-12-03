import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_count
namespace Kosaraju
open AUXLib SumLib
noncomputable section

theorem zrange_sum_Znth_replace_inside_0 {hi idx x:Int} {l:List Int}
    (h:0≤idx ∧ idx<hi) (hl:hi≤Zlength l) :
    zrange_sum_Znth 0 hi (replace_Znth idx x l)=zrange_sum_Znth 0 hi l-Znth idx l 0+x := by
  have hleft : zrange_sum_Znth 0 idx (replace_Znth idx x l)=zrange_sum_Znth 0 idx l := by
    apply sum_Z_range_ext
    intro k hk
    exact Znth_replace_Znth_Diff 0 l idx k x (by omega) (by omega) (by omega)
  have hright : zrange_sum_Znth (idx+1) hi (replace_Znth idx x l)=zrange_sum_Znth (idx+1) hi l := by
    apply sum_Z_range_ext
    intro k hk
    exact Znth_replace_Znth_Diff 0 l idx k x (by omega) (by omega) (by omega)
  rw [zrange_sum_Znth_split 0 idx hi _ (by omega),zrange_sum_Znth_split idx (idx+1) hi _ (by omega),
    zrange_sum_Znth_single,hleft,hright,Znth_replace_Znth_Same 0 l idx x (by omega),
    zrange_sum_Znth_split 0 idx hi l (by omega),zrange_sum_Znth_split idx (idx+1) hi l (by omega),
    zrange_sum_Znth_single]
  omega
theorem transpose_count_ready_zero {n:Int} {cnt:List Int}
    (h:∀k,0≤k ∧ k<n → Znth k cnt 0=0) : transpose_count_ready n 0 cnt := by
  refine ⟨sum_Z_range_eq_zero 0 n _ h,?_⟩
  intro k hk; rw [h k hk]
theorem transpose_count_ready_step {n j v:Int} {cnt:List Int}
    (hv:0≤v ∧ v<n) (hl:n≤Zlength cnt) (h:transpose_count_ready n j cnt) :
    transpose_count_ready n (j+1) (replace_Znth v (Znth v cnt 0+1) cnt) := by
  constructor
  · rw [zrange_sum_Znth_replace_inside_0 hv hl,h.1]; omega
  · intro k hk
    by_cases he:k=v
    · subst k
      rw [Znth_replace_Znth_Same 0 cnt v _ (by omega)]
      have := h.2 v hv; omega
    · rw [Znth_replace_Znth_Diff 0 cnt v k _ (by omega) (by omega) (Ne.symm he)]
      exact h.2 k hk
theorem transpose_count_ready_prefix_start {n m:Int} {cnt:List Int}
    (h:transpose_count_ready n m cnt) : transpose_prefix_inv n m 0 0 cnt cnt := by
  refine ⟨h.1,?_,h.2,fun _ _ => rfl⟩
  exact (sum_Z_range_empty 0 0 _ (le_refl _)).symm
theorem transpose_prefix_inv_sum_bounds {n m v s:Int} {rr cnt:List Int}
    (hv:0≤v ∧ v≤n) (h:transpose_prefix_inv n m v s rr cnt) : 0≤s ∧ s≤m := by
  have := zrange_sum_Znth_split 0 v n cnt hv
  have := zrange_sum_Znth_nonneg 0 v cnt (fun k hk => h.2.2.1 k ⟨hk.1,by omega⟩)
  have := zrange_sum_Znth_nonneg v n cnt (fun k hk => h.2.2.1 k ⟨by omega,hk.2⟩)
  rcases h with ⟨h1,h2,_⟩; omega
theorem transpose_prefix_inv_next_bound {n m v s:Int} {rr cnt:List Int}
    (hv:0≤v ∧ v<n) (h:transpose_prefix_inv n m v s rr cnt) : s+Znth v rr 0≤m := by
  have hsplit := zrange_sum_Znth_split 0 (v+1) n cnt (by omega)
  have he := sum_Z_range_extend_right 0 v (fun k => Znth k cnt 0) hv.1
  have hn := zrange_sum_Znth_nonneg (v+1) n cnt (fun k hk => h.2.2.1 k ⟨by omega,hk.2⟩)
  change zrange_sum_Znth 0 (v+1) cnt=zrange_sum_Znth 0 v cnt+Znth v cnt 0 at he
  have ht := h.2.2.2 v ⟨le_refl _,hv.2⟩
  rcases h with ⟨h1,h2,_⟩; omega
theorem transpose_prefix_inv_step {n m v s:Int} {rr cnt:List Int}
    (hv:0≤v ∧ v<n) (hl:n≤Zlength rr) (h:transpose_prefix_inv n m v s rr cnt) :
    transpose_prefix_inv n m (v+1) (s+Znth v rr 0) (replace_Znth v s rr) cnt := by
  refine ⟨h.1,?_,h.2.2.1,?_⟩
  · have he := sum_Z_range_extend_right 0 v (fun k => Znth k cnt 0) hv.1
    change zrange_sum_Znth 0 (v+1) cnt=zrange_sum_Znth 0 v cnt+Znth v cnt 0 at he
    rw [he,←h.2.1,h.2.2.2 v ⟨le_refl _,hv.2⟩]
  · intro k hk
    rw [Znth_replace_Znth_Diff 0 rr v k s (by omega) (by omega) (by omega)]
    exact h.2.2.2 k ⟨by omega,hk.2⟩
theorem transpose_scatter_inv_from_prefix {n m:Int} {col rr pos cnt:List Int}
    (hm:0≤m) (hp:transpose_prefix_inv n m n m rr cnt)
    (hc:transpose_count_values n m col cnt) (ho:transpose_prefix_offsets n n rr pos cnt) :
    transpose_scatter_inv n m 0 col rr pos := by
  apply transpose_scatter_inv_start hm ho.2.1
  · intro v hv
    rw [(ho.2.2.1 v hv).1,(ho.2.2.1 v hv).2]
  · intro v hv
    rw [(ho.2.2.1 v hv).1,←hc v hv]
    have hs := zrange_sum_Znth_split 0 v n cnt (by omega)
    have ht := zrange_sum_Znth_split v (v+1) n cnt (by omega)
    rw [zrange_sum_Znth_single] at ht
    have := zrange_sum_Znth_nonneg 0 v cnt (fun k hk => hp.2.2.1 k ⟨hk.1,by omega⟩)
    have := zrange_sum_Znth_nonneg (v+1) n cnt (fun k hk => hp.2.2.1 k ⟨by omega,hk.2⟩)
    have := hp.1
    omega
end
end Kosaraju
