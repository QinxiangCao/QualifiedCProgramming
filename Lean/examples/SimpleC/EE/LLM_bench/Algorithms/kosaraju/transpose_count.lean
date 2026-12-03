import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_model
namespace Kosaraju
open AUXLib SumLib
noncomputable section

theorem zrange_sum_Znth_nonneg (lo hi:Int) (l:List Int)
    (h:∀k,lo≤k ∧ k<hi → 0≤Znth k l 0) : 0≤zrange_sum_Znth lo hi l :=
  sum_nonneg _ _ h
theorem zrange_sum_Znth_split (lo mid hi:Int) (l:List Int) (h:lo≤mid ∧ mid≤hi) :
    zrange_sum_Znth lo hi l=zrange_sum_Znth lo mid l+zrange_sum_Znth mid hi l :=
  sum_Z_range_split lo mid hi _ h
theorem zrange_sum_Znth_single (i:Int) (l:List Int) : zrange_sum_Znth i (i+1) l=Znth i l 0 :=
  sum_Z_range_single i _
theorem zrange_count_value_nonneg (lo hi v:Int) (col:List Int) : 0≤zrange_count_value lo hi v col := by
  apply sum_nonneg
  intro i hi
  split <;> omega
theorem zrange_count_value_mono (lo mid hi v:Int) (col:List Int) (h:lo≤mid ∧ mid≤hi) :
    zrange_count_value lo mid v col≤zrange_count_value lo hi v col := by
  have he := sum_Z_range_split lo mid hi (fun i => if Znth i col 0=v then 1 else 0) h
  change zrange_count_value lo hi v col=zrange_count_value lo mid v col+zrange_count_value mid hi v col at he
  have := zrange_count_value_nonneg mid hi v col
  omega
theorem zrange_count_value_extend (lo hi v:Int) (col:List Int) (h:lo≤hi) :
    zrange_count_value lo (hi+1) v col=zrange_count_value lo hi v col+(if Znth hi col 0=v then 1 else 0) :=
  sum_Z_range_extend_right lo hi _ h
theorem zrange_count_value_extend_hit (lo hi v:Int) (col:List Int) (h:lo≤hi) (hv:Znth hi col 0=v) :
    zrange_count_value lo (hi+1) v col=zrange_count_value lo hi v col+1 := by
  rw [zrange_count_value_extend lo hi v col h,if_pos hv]
theorem zrange_count_value_zero (v:Int) (col:List Int) : zrange_count_value 0 0 v col=0 :=
  sum_Z_range_empty 0 0 _ (le_refl _)

theorem transpose_count_values_zero {n:Int} {cnt col:List Int}
    (h:∀v,0≤v ∧ v<n → Znth v cnt 0=0) : transpose_count_values n 0 col cnt := by
  intro v hv
  rw [h v hv,zrange_count_value_zero]
theorem transpose_count_values_step {n j v:Int} {col cnt:List Int}
    (h:transpose_count_values n j col cnt) (hv:0≤v ∧ v<n) (hl:n≤Zlength cnt)
    (hj:0≤j) (hit:Znth j col 0=v) :
    transpose_count_values n (j+1) col (replace_Znth v (Znth v cnt 0+1) cnt) := by
  intro k hk
  rw [zrange_count_value_extend 0 j k col hj]
  by_cases he:k=v
  · subst k
    rw [Znth_replace_Znth_Same 0 cnt v _ (by omega),h v hv,if_pos hit]
  · rw [Znth_replace_Znth_Diff 0 cnt v k _ (by omega) (by omega) (Ne.symm he),h k hk,
      if_neg (by intro hx; exact he (hx.symm.trans hit)),Int.add_zero]

theorem transpose_scatter_inv_start {n m:Int} {rr pos col:List Int} (hm:0≤m)
    (hl:n≤Zlength pos) (hp:∀v,0≤v ∧ v<n → Znth v pos 0=Znth v rr 0)
    (hb:∀v,0≤v ∧ v<n → 0≤Znth v rr 0 ∧ Znth v rr 0+zrange_count_value 0 m v col≤m) :
    transpose_scatter_inv n m 0 col rr pos := by
  refine ⟨⟨le_refl _,hm⟩,hl,?_,hb⟩
  intro v hv
  rw [hp v hv,zrange_count_value_zero,Int.add_zero]
theorem transpose_scatter_inv_current_bound {n m j v:Int} {col rr pos:List Int}
    (h:transpose_scatter_inv n m j col rr pos) (hv:0≤v ∧ v<n)
    (hj:0≤j ∧ j<m) (hit:Znth j col 0=v) : 0≤Znth v pos 0 ∧ Znth v pos 0<m := by
  have hp := h.2.2.1 v hv
  have hb := h.2.2.2 v hv
  have := zrange_count_value_nonneg 0 j v col
  have := zrange_count_value_extend_hit 0 j v col hj.1 hit
  have := zrange_count_value_mono 0 (j+1) m v col (by omega)
  omega
theorem transpose_scatter_inv_step {n m j v:Int} {col rr pos:List Int}
    (h:transpose_scatter_inv n m j col rr pos) (hv:0≤v ∧ v<n)
    (hj:0≤j ∧ j<m) (hit:Znth j col 0=v) :
    transpose_scatter_inv n m (j+1) col rr (replace_Znth v (Znth v pos 0+1) pos) := by
  refine ⟨⟨by omega,by omega⟩,?_,?_,h.2.2.2⟩
  · rw [Zlength_replace_Znth]; exact h.2.1
  · intro k hk
    have hl:=h.2.1
    rw [zrange_count_value_extend 0 j k col hj.1]
    by_cases he:k=v
    · subst k
      rw [Znth_replace_Znth_Same 0 pos v _ (by omega),h.2.2.1 v hv,if_pos hit]
      omega
    · rw [Znth_replace_Znth_Diff 0 pos v k _ (by omega) (by omega) (Ne.symm he),h.2.2.1 k hk,
        if_neg (by intro hx; exact he (hx.symm.trans hit)),Int.add_zero]

theorem transpose_prefix_offsets_start {n:Int} {rr pos cnt:List Int}
    (hr:n≤Zlength rr) (hp:n≤Zlength pos) (he:∀k,0≤k ∧ k<n → Znth k rr 0=Znth k cnt 0) :
    transpose_prefix_offsets n 0 rr pos cnt := by
  exact ⟨hr,hp,fun k hk => False.elim (by omega),he⟩
theorem transpose_prefix_offsets_step {n v s:Int} {rr pos cnt:List Int}
    (h:transpose_prefix_offsets n v rr pos cnt) (hv:0≤v ∧ v<n)
    (hs:s=zrange_sum_Znth 0 v cnt) :
    transpose_prefix_offsets n (v+1) (replace_Znth v s rr) (replace_Znth v s pos) cnt := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [Zlength_replace_Znth]; exact h.1
  · rw [Zlength_replace_Znth]; exact h.2.1
  · intro k hk
    have hr:=h.1; have hp:=h.2.1
    by_cases he:k=v
    · subst k
      rw [Znth_replace_Znth_Same 0 rr v s (by omega),Znth_replace_Znth_Same 0 pos v s (by omega)]
      exact ⟨hs,hs⟩
    · rw [Znth_replace_Znth_Diff 0 rr v k s (by omega) (by omega) (Ne.symm he),
        Znth_replace_Znth_Diff 0 pos v k s (by omega) (by omega) (Ne.symm he)]
      exact h.2.2.1 k ⟨hk.1,by omega⟩
  · intro k hk
    have hr:=h.1
    rw [Znth_replace_Znth_Diff 0 rr v k s (by omega) (by omega) (by omega)]
    exact h.2.2.2 k ⟨by omega,hk.2⟩
end
end Kosaraju
