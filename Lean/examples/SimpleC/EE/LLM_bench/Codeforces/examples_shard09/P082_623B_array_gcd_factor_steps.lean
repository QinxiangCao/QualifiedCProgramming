import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_factor_bounds
namespace CF09P082
open AUXLib
noncomputable section

theorem extract_quotient {v0 v d:Int} {fs:List Int} (h:AddFactorsExtract v0 v d fs)
    (hlen:1≤Zlength fs) (hrem:Z.rem v d=0) : AddFactorsExtract v0 (Z.quot v d) d fs := by
  have hs:=quotient_scan h hlen hrem
  have hv:=h.1.1
  have hd:=h.2.2.1
  have hq:Z.quot v d=v/d:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  have hle:Z.quot v d≤v:=by rw [hq]; exact Int.ediv_le_self d (by omega)
  have hpow:0≤Z.pow 2 (Zlength fs-1):=by rw [power_nat _ (by omega)]; positivity
  refine ⟨hs.1,hs.2.1,hd,h.2.2.2.1,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left hle hpow) h.2.2.2.2

theorem quotient_bounds {v0 v d:Int} {fs:List Int} (hv0:1≤v0) (h:AddFactorsExtract v0 v d fs)
    (hlen:1≤Zlength fs) (hrem:Z.rem v d=0) : 1≤Z.quot v d ∧ Z.quot v d≤v0 := by
  have hs:=quotient_scan h hlen hrem
  exact ⟨hs.1.1,positive_dvd_le (by have hh:=hs.1.1; omega) (by omega) hs.1.2.1⟩

theorem trial_bound {d v0:Int} (hd:2≤d) (hv:v0≤1000000001) (hdd:d*d≤v0) : d+1≤31624 := by
  nlinarith
end
end CF09P082
