import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_vc_bounds
namespace CF09P093
open AUXLib
noncomputable section

theorem zeros_snoc (i:Int) (hi:0≤i) : Zeros i++[0]=Zeros (i+1) := by
  unfold Zeros
  rw [show (i+1).toNat=i.toNat+1 by omega,List.replicate_add]
  rfl

theorem pow2_step (i m:Int) (hi:1≤i) : (Pow2Mod (i-1) m*2)%m=Pow2Mod i m := by
  unfold Pow2Mod
  rw [if_neg (by omega),if_neg (by omega)]
  rw [Int.mul_emod ((2:Int)^(i-1).toNat%m) 2 m,Int.emod_emod,←Int.mul_emod]
  have he:i.toNat=(i-1).toNat+1:=by omega
  rw [he,pow_succ]

theorem pow2_table_extend (xs:List Int) (i m:Int) (hi:1≤i) (hm:0<m) (hlen:Zlength xs=i)
    (hold:∀k:Int,0≤k ∧ k<i → Znth k xs 0=Pow2Mod k m) :
    ∀k:Int,0≤k ∧ k<i+1 →
      Znth k (xs++[Z.rem (Znth (i-1) xs 0*2) m]) 0=Pow2Mod k m := by
  have hlast:=hold (i-1) ⟨by omega,by omega⟩
  have hbound:=pow2_bounds (i-1) m hm
  have hnew:Z.rem (Znth (i-1) xs 0*2) m=Pow2Mod i m:=by
    rw [hlast,rem_nonnegative _ m (by omega),pow2_step i m hi]
  intro k hk
  rw [hnew]
  by_cases he:k<i
  · have hkn:k.toNat<xs.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hlen; omega
    simp only [Znth,List.getD,List.getElem?_append_left hkn]
    exact hold k ⟨hk.1,he⟩
  · have hki:k=i:=by omega
    subst k
    have hn:i.toNat=xs.length:=by simp only [Zlength,Int.ofNat_eq_coe] at hlen; omega
    simp only [Znth,hn,List.getD,List.getElem?_append_right (show xs.length≤xs.length by omega),Nat.sub_self,
      List.getElem?_cons_zero,Option.getD_some]

theorem row_blocked_step (m n i j:Int) (hj:1≤j) :
    RowBlocked m n i j=(RowBlocked m n i (j-1)+RowBrow m n i j)%m := by
  unfold RowBlocked Blocked RowBrow
  have he:j.toNat=(j-1).toNat+1:=by omega
  rw [he,BlockedNat]
  have hj':((j-1).toNat:Int)+1=j:=by omega
  rw [hj']

theorem dpa_step (m n i:Int) (hi:1≤i) :
    DPA m n i=replace_Znth i (ARowVal (DPA m n (i-1)) (DPQ m n (i-1)) i m) (DPA m n (i-1)) := by
  unfold DPA DPQ
  have he:i.toNat=(i-1).toNat+1:=by omega
  rw [he,DPNat]
  have he':((i-1).toNat:Int)+1=i:=by omega
  rw [he']

theorem dpa_step_nth (m n i:Int) (hi:1≤i) (hin:i≤n) (hm:0<m) :
    Znth i (DPA m n i) 0=ARowVal (DPA m n (i-1)) (DPQ m n (i-1)) i m := by
  rw [dpa_step m n i hi]
  apply Znth_replace_Znth_Same
  have hl:Zlength (DPA m n (i-1))=n+2:=(dp_properties m n (i-1).toNat hm (by omega)).1
  omega

theorem row_run_step (m n i c:Int) (hc:0≤c) :
    RowRun m n i (c+1)=(RowRun m n i c+RowC (DPA m n (i-1)) (DPQ m n (i-1)) i m c)%m := by
  unfold RowRun RunUpto
  rw [show (c+1).toNat=c.toNat+1 by omega,RunNat]
  rw [Int.toNat_of_nonneg hc]

theorem row_run_zero (m n i:Int) : RowRun m n i 0=0 := rfl
theorem row_blocked_zero (m n i:Int) : RowBlocked m n i 0=0 := rfl
theorem qpartial_zero (m n i:Int) : QPartial m n i 0=DPQ m n (i-1) := rfl

theorem qpartial_step (m n i t:Int) (ht:0≤t) (hi:i+t≤2*n) :
    QPartial m n i (t+1)=replace_Znth (i+t)
      ((Znth (i+t) (QPartial m n i t) 0+RowP m n i t)%m) (QPartial m n i t) := by
  unfold QPartial RowP
  rw [show (t+1).toNat=t.toNat+1 by omega,QAfterNat]
  rw [Int.toNat_of_nonneg ht,if_pos hi]

theorem qpartial_full (m n i:Int) (hi:1≤i) : QPartial m n i i=DPQ m n i := by
  unfold QPartial DPQ DPA
  conv_rhs => rw [show i.toNat=(i-1).toNat+1 by omega,DPNat]
  have he:((i-1).toNat:Int)+1=i:=by omega
  rw [he]
end
end CF09P093
