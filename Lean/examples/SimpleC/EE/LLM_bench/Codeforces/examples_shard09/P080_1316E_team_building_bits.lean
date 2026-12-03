import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_lib
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem shift_right (x k:Int) (hk:0≤k) : Z.shiftr x k=x>>>k.toNat := by
  cases k with
  | negSucc k => omega
  | ofNat k => cases k with
    | zero => change x<<<0=x>>>0; rw [Int.shiftLeft_zero,Int.shiftRight_zero]
    | succ k => rfl

theorem and_one (a:Int) : Z.land a 1=a%2 := by
  change Z.land a (Z.ones 1)=a%2
  rw [Z.land_ones a 1 (by omega)]
  exact Int.fmod_eq_emod_of_nonneg _ (by decide)

theorem bit_value (a:Int) (n:Nat) (ha:0≤a) :
    (if Z.testbit a (n:Int) then (1:Int) else 0)=(a/(2:Int)^n)%2 := by
  cases a with
  | negSucc a => omega
  | ofNat a =>
    simp only [Z.testbit,Nat.testBit_eq_decide_div_mod_eq]
    have hr:=Nat.mod_lt (a/2^n) (by decide:0<2)
    rw [show (2:Int)^n=Int.ofNat (2^n) from (Int.natCast_pow 2 n).symm]
    change (if decide (a/2^n%2=1) then (1:Int) else 0)=Int.ofNat (a/2^n%2)
    split <;> simp_all only [decide_eq_true_eq,Int.ofNat_eq_coe] <;> omega

theorem shift_bit (a k:Int) (ha:0≤a) (hk:0≤k) :
    Z.land (Z.shiftr a k) 1=if Z.testbit a k then 1 else 0 := by
  rw [and_one,shift_right a k hk,Int.shiftRight_eq_div_pow,Int.natCast_pow]
  have h:=bit_value a k.toNat ha
  simpa only [Int.toNat_of_nonneg hk,Nat.cast_ofNat] using h.symm

theorem shift_succ (a k:Int) (hk:0≤k) :
    Z.shiftr (Z.shiftr a k) 1=Z.shiftr a (k+1) := by
  rw [shift_right _ 1 (by omega),shift_right a k hk,shift_right a (k+1) (by omega)]
  rw [←Int.shiftRight_add]
  congr 1
  omega

theorem shift_large_zero {a k:Int} (ha:0≤a ∧ a<128) (hk:7≤k) : Z.shiftr a k=0 := by
  rw [shift_right a k (by omega),Int.shiftRight_eq_div_pow]
  have hp:128≤(2:Nat)^k.toNat:=by
    have h:=Nat.pow_le_pow_right (by decide:0<2) (show 7≤k.toNat by omega)
    exact h
  apply Int.ediv_eq_zero_of_lt ha.1
  omega

def BitSum (v:Int) (bits:List Int) : Int := (bits.map (fun b => if Z.testbit v b then (1:Int) else 0)).foldr (·+·) 0

theorem bitsum_append (v:Int) (a b:List Int) : BitSum v (a++b)=BitSum v a+BitSum v b := by
  unfold BitSum
  simp only [List.foldr_map]
  exact fold_Zsum_app a b _

theorem bitsum_bounds (v:Int) (bits:List Int) : 0≤BitSum v bits ∧ BitSum v bits≤Zlength bits := by
  induction bits with
  | nil => exact ⟨le_refl _,le_refl _⟩
  | cons b bs ih =>
    simp only [BitSum,List.map_cons,List.foldr_cons,Zlength_cons] at *
    split <;> omega

theorem range_split {mid high:Int} (h:0≤mid ∧ mid≤high) : Zrange 0 high=Zrange 0 mid++Zrange mid high := by
  unfold Zrange
  rw [show (high-0).toNat=(mid-0).toNat+(high-mid).toNat by omega,Zrange_aux_app]
  congr 2
  simp only [Int.ofNat_eq_coe]
  omega

theorem range_snoc {k:Int} (h:0≤k) : Zrange 0 (k+1)=Zrange 0 k++[k] := by
  rw [range_split ⟨h,by omega⟩]
  congr 1
  unfold Zrange
  rw [show (k+1-k).toNat=1 by omega]
  rfl

theorem popcount_initial (v:Int) : BitCountProgress v v 0 := by
  refine ⟨0,⟨by omega,by omega⟩,?_,rfl⟩
  rw [shift_right v 0 (by omega),Int.toNat_zero,Int.shiftRight_zero]

theorem popcount_step {v r c:Int} (hv:0≤v ∧ v<128) (hr:r≠0) (hs:BitCountProgress v r c) :
    BitCountProgress v (Z.shiftr r 1) (c+Z.land r 1) := by
  rcases hs with ⟨k,hk,hrk,hc⟩
  have hk7:k<7:=by
    by_contra hn
    have hz:=shift_large_zero hv (show 7≤k by omega)
    omega
  refine ⟨k+1,⟨by omega,by omega⟩,?_,?_⟩
  · rw [hrk,shift_succ v k hk.1]
  · change c+Z.land r 1=BitSum v (Zrange 0 (k+1))
    rw [range_snoc hk.1,bitsum_append,hrk,shift_bit v k hv.1 hk.1]
    change c+(if Z.testbit v k then 1 else 0)=BitSum v (Zrange 0 k)+((if Z.testbit v k then 1 else 0)+0)
    change c=BitSum v (Zrange 0 k) at hc
    omega

theorem popcount_step_bound {v r c:Int} (hv:0≤v ∧ v<128) (hr:r≠0) (hs:BitCountProgress v r c) :
    c+Z.land r 1≤7 := by
  rcases hs with ⟨k,hk,hrk,hc⟩
  have hk7:k<7:=by
    by_contra hn
    have hz:=shift_large_zero hv (show 7≤k by omega)
    omega
  have hb:=(bitsum_bounds v (Zrange 0 k)).2
  have hlen:Zlength (Zrange 0 k)=k:=by
    simp only [Zrange,Zlength]
    have hl:∀n:Nat,∀lo:Int,(Zrange_aux lo n).length=n:=by
      intro n; induction n with
      | zero => intro lo; rfl
      | succ n ih => intro lo; simp only [Zrange_aux,List.length_cons,ih]
    rw [hl]
    simp only [Int.ofNat_eq_coe]
    omega
  change c=BitSum v (Zrange 0 k) at hc
  rw [hrk,shift_bit v k hv.1 hk.1]
  split <;> omega
end
end CF09P080
