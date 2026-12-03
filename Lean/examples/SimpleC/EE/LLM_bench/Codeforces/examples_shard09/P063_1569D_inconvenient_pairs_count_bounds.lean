import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_count_runs
namespace CF09P063
open AUXLib
noncomputable section

theorem choose_two_twice_le (n:Int) : 2*(n*(n-1)/2)≤n*(n-1) := by omega

theorem pair_count_plus_run_cap {g k:List Int} {i j total:Int}
    (hr:0≤i ∧ i≤j) (hj:j≤300000) (hc:PairCountPrefix g k i total) :
    total+(j-i)*(j-i-1)/2≤45000000000 := by
  have hb:=pair_count_bounds hr.1 hc
  have hd1:=choose_two_twice_le i
  have hd2:=choose_two_twice_le (j-i)
  have hcross:=mul_nonneg hr.1 (show 0≤j-i by omega)
  have hjcap:=mul_nonneg (show 0≤j by omega) (show 0≤300000-j by omega)
  nlinarith

theorem choose_two_cap {n:Int} (hn:0≤n ∧ n≤300000) :
    0≤n*(n-1)/2 ∧ n*(n-1)/2≤45000000000 := by
  refine ⟨choose_two_nonnegative hn.1,?_⟩
  have hd:=choose_two_twice_le n
  have hc:=mul_nonneg hn.1 (show 0≤300000-n by omega)
  nlinarith

theorem count_group_upper {g k:List Int} {i j p total:Int}
    (hr:0≤i ∧ i≤j) (hj:j≤300000) (hc:CountGroupPhase g k i j p total) : total≤45000000000 := by
  obtain ⟨before,hbefore,he⟩:=hc
  have hb:=pair_count_plus_run_cap hr hj hbefore
  have hn:=pair_card_nonnegative i p (fun ij => ij.1<ij.2 ∧ Znth ij.1 k 0=Znth ij.2 k 0)
  change 0≤SameKeyCountRange k i p at hn
  omega
end
end CF09P063
