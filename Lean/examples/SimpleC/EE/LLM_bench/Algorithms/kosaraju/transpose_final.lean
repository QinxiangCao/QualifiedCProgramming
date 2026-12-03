import SimpleC.EE.LLM_bench.Algorithms.kosaraju.transpose_layout
namespace Kosaraju
open AUXLib SumLib
noncomputable section

theorem transpose_prefix_end {n m:Int} {col rr pos cnt:List Int} (hn:1≤n)
    (hl:Zlength rr=n+1) (hp:transpose_prefix_inv n m n m rr cnt)
    (hc:transpose_count_values n m col cnt) (ho:transpose_prefix_offsets n n rr pos cnt) :
    transpose_prefix_inv n m n m (replace_Znth n m rr) cnt ∧
    transpose_prefix_offsets n n (replace_Znth n m rr) pos cnt := by
  have hr : ∀k,0≤k ∧ k<n → Znth k (replace_Znth n m rr) 0=Znth k rr 0 := by
    intro k hk
    exact Znth_replace_Znth_Diff 0 rr n k m (by omega) (by omega) (by omega)
  refine ⟨⟨hp.1,hp.2.1,hp.2.2.1,?_⟩,?_,ho.2.1,?_,?_⟩
  · intro k hk; omega
  · rw [Zlength_replace_Znth]; exact ho.1
  · intro k hk; rw [hr k hk]; exact ho.2.2.1 k hk
  · intro k hk; omega

theorem transpose_prefix_zero {n m v s:Int} {rr cnt:List Int}
    (hv:0≤v ∧ v<n) (hl:n≤Zlength rr) (hp:transpose_prefix_inv n m v s rr cnt)
    (hz:0<v → csr_lo 0 rr=0) : csr_lo 0 (replace_Znth v s rr)=0 := by
  unfold csr_lo
  by_cases he:v=0
  · subst v
    rw [Znth_replace_Znth_Same 0 rr 0 s (by omega)]
    have hs:=hp.2.1
    unfold zrange_sum_Znth at hs
    rw [sum_Z_range_empty 0 0 _ (le_refl _)] at hs
    exact hs
  · rw [Znth_replace_Znth_Diff 0 rr v 0 s (by omega) (by omega) he]
    exact hz (by omega)

theorem transpose_prefix_entry_bounds {n m v s:Int} {rr:List Int}
    (hv:0≤v ∧ v<n) (hl:n≤Zlength rr) (hs:0≤s ∧ s≤m)
    (hb:∀k,0≤k ∧ k<n → 0≤Znth k rr 0 ∧ Znth k rr 0≤m) :
    ∀k,0≤k ∧ k<n → 0≤Znth k (replace_Znth v s rr) 0 ∧ Znth k (replace_Znth v s rr) 0≤m := by
  intro k hk
  by_cases he:k=v
  · subst k; rw [Znth_replace_Znth_Same 0 rr v s (by omega)]; exact hs
  · rw [Znth_replace_Znth_Diff 0 rr v k s (by omega) (by omega) (Ne.symm he)]; exact hb k hk
end
end Kosaraju
