import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_wvalue
namespace CF09P093
open AUXLib
noncomputable section

theorem normalized_rem (x m:Int) (hm:0<m) : Z.rem (Z.rem x m+m) m=x%m := by
  have hb:=rem_signed_bounds x m hm
  rw [rem_nonnegative _ m (by omega)]
  change (x.tmod m+m)%m=x%m
  rw [Int.tmod_eq_emod]
  by_cases h:0≤x ∨ m∣x
  · rw [if_pos h,Nat.cast_zero,sub_zero,Int.add_emod_right,Int.emod_emod]
  · rw [if_neg h,←Int.eq_natAbs_of_nonneg (show 0≤m by omega),sub_add_cancel,Int.emod_emod]

theorem row_a_value (m n i blocked:Int) (p a q:List Int) (hi:1≤i) (hm:0<m)
    (hp:Znth (i-1) p 0=Pow2Mod (i-1) m) (ha:a=DPA m n (i-1))
    (hq:q=DPQ m n (i-1)) (hb:blocked=RowBlocked m n i (i-1)) :
    Z.rem (Z.rem (Znth (i-1) p 0-blocked) m+m) m=ARowVal a q i m := by
  rw [normalized_rem _ m hm,hp,hb,ha,hq]
  unfold ARowVal RowBlocked
  rw [Int.add_emod_right,Int.emod_emod]

theorem range_after_replace (l:List Int) (idx value lo hi:Int) (hidx:0≤idx ∧ idx<Zlength l)
    (hlo:0≤lo) (hhi:hi≤Zlength l) (f:Int → Int) (hval:value=f idx)
    (hold:∀k:Int,lo≤k ∧ k<idx → Znth k l 0=f k) (hstop:hi=idx+1) :
    ∀k:Int,lo≤k ∧ k<hi → Znth k (replace_Znth idx value l) 0=f k := by
  intro k hk
  by_cases he:k=idx
  · subst k
    rw [Znth_replace_Znth_Same 0 l idx value hidx,hval]
  · rw [Znth_replace_Znth_Diff 0 l idx k value hidx ⟨by omega,by omega⟩ (by omega)]
    exact hold k ⟨by omega,by omega⟩
end
end CF09P093
