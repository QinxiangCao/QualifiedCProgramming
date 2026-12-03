import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_factors
namespace CF09P082
open AUXLib
noncomputable section

theorem power_nat (k:Int) (hk:0≤k) : Z.pow 2 k=(2:Int)^k.toNat := by
  cases k <;> first | rfl | omega

theorem factor_count_bound {v0 v len:Int} (hl:0≤len) (hv:1≤v) (hv0:v0≤1000000001)
    (hbound:Z.pow 2 len*v≤v0) : len≤29 := by
  rw [power_nat len hl] at hbound
  have hpos:0<(2:Int)^len.toNat:=by positivity
  by_contra hn
  have hpow:(2:Int)^30≤2^len.toNat:=pow_le_pow_right₀ (by decide) (show 30≤len.toNat by omega)
  norm_num at hpow
  nlinarith

theorem residual_prime {v d:Int} (hv:1≤v) (hd:2≤d) (hdd:v<d*d)
    (scan:∀q:Int,2≤q → q<d → ¬q∣v) : v=1 ∨ Prime v := by
  by_cases he:v=1
  · exact Or.inl he
  right
  apply Nat.prime_def_lt.mpr
  refine ⟨by omega,?_⟩
  intro m hm hdiv
  by_cases hm1:m=1
  · exact hm1
  obtain ⟨t,ht⟩:=hdiv
  have hprod:v=(m:Int)*(t:Int):=by
    have hh:=congrArg (fun n:Nat => (n:Int)) ht
    simpa only [Int.natCast_mul,Int.toNat_of_nonneg (by omega : 0≤v)] using hh
  have hm2:(2:Int)≤m:=by
    have hm0:(0:Nat)≠m:=by intro hz; subst m; simp only [Nat.cast_zero,zero_mul] at hprod; omega
    omega
  have ht2:(2:Int)≤t:=by
    have hmn:(m:Int)<v:=by omega
    have ht0:(0:Int)≤t:=by omega
    by_contra hnt
    have htle:(t:Int)≤1:=by omega
    nlinarith
  have hmd:d≤(m:Int):=by
    by_contra hnm
    exact scan m hm2 (by omega) ⟨t,hprod⟩
  have htd:d≤(t:Int):=by
    by_contra hnt
    apply scan t ht2 (by omega)
    exact ⟨m,by rw [hprod]; ring⟩
  nlinarith

theorem doubling_division {len v0 v d w:Int} (hl:1≤len) (hd:2≤d) (hw:1≤w)
    (he:v=d*w) (hb:Z.pow 2 (len-1)*v≤v0) : Z.pow 2 len*w≤v0 := by
  have hp:0<Z.pow 2 (len-1):=by rw [power_nat _ (by omega)]; positivity
  have hepow:Z.pow 2 len=2*Z.pow 2 (len-1):=by
    rw [power_nat _ (by omega),power_nat _ (by omega)]
    rw [show len.toNat=(len-1).toNat+1 by omega,pow_succ]
    ring
  rw [hepow]
  have hsmall:2*w≤v:=by nlinarith
  calc
    2*Z.pow 2 (len-1)*w=Z.pow 2 (len-1)*(2*w):=by ring
    _≤Z.pow 2 (len-1)*v:=mul_le_mul_of_nonneg_left hsmall (le_of_lt hp)
    _≤v0:=hb

theorem quotient_scan {v0 v d:Int} {fs:List Int} (h:AddFactorsExtract v0 v d fs)
    (hlen:1≤Zlength fs) (hrem:Z.rem v d=0) : AddFactorsScan v0 (Z.quot v d) d fs := by
  have hv:=h.1.1
  have hd:=h.2.2.1
  have hdv: d∣v:=(rem_dvd (by omega) (by omega)).mp hrem
  have hq:Z.quot v d=v/d:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have he:v=d*(v/d):=(Int.mul_ediv_cancel' hdv).symm
  have hw:1≤v/d:=by
    have h0:0≤v/d:=Int.ediv_nonneg (by omega) (by omega)
    by_contra hn
    have hz:v/d=0:=by omega
    rw [hz,mul_zero] at he
    omega
  rw [hq]
  refine ⟨factors_divide h.1 hd hw he h.2.2.2.1 h.2.1,?_,doubling_division hlen hd hw he h.2.2.2.2⟩
  intro q hq2 hqd hdiv
  apply h.2.1 q hq2 hqd
  exact hdiv.trans ⟨d,he.trans (mul_comm d (v/d))⟩

theorem scan_residual {v0 v d:Int} {fs:List Int} (h:AddFactorsScan v0 v d fs)
    (hd:2≤d) (hdd:v<d*d) : AddFactorsResidual v0 v fs :=
  ⟨h.1,residual_prime h.1.1 hd hdd h.2.1,h.2.2⟩
end
end CF09P082
