import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_contract
namespace CF09P082
open AUXLib
noncomputable section

theorem partial_bound {a:List Int} {del change p i l r c:Int}
    (hn:Zlength a≤1000000) (hd:0≤del ∧ del≤1000000000) (hc:0≤change ∧ change≤1000000000)
    (h:PartialPlanCost a del change p i l r c) : 0≤c ∧ c≤1000000000000000 := by
  have hnon:=partial_nonnegative hd.1 hc.1 h
  obtain ⟨hl,hlr,hr,hi,v,hv,he⟩:=partial_plan_adjustment.mp h
  have hvb:=adjustment_bound hc.1 hv
  have hlen:Zlength (sublist 0 l a++sublist r i a)=i-(r-l):=by
    rw [Zlength_app,slice_length a ⟨by omega,hl⟩ (by omega),slice_length a ⟨by omega,hr⟩ hi]
    omega
  rw [hlen] at hvb
  have hdel: (r-l)*del≤(r-l)*1000000000:=mul_le_mul_of_nonneg_left hd.2 (by omega)
  have hchange:(i-(r-l))*change≤(i-(r-l))*1000000000:=mul_le_mul_of_nonneg_left hc.2 (by omega)
  refine ⟨hnon,?_⟩
  nlinarith

theorem dp_cost_bound {S:Int→Prop} {v:Int} (h:DPValue S v)
    (hs:∀c,S c→0≤c ∧ c≤1000000000000000) : v=INF ∨ (0≤v ∧ v≤1000000000000000) := by
  rcases dp_normal.mp h with h | h
  · exact Or.inr (hs v h.1)
  · exact Or.inl h.1

theorem state_cost_bounds {a:List Int} {del change p i keep fresh cut after:Int}
    (hn:Zlength a≤1000000) (hd:0≤del ∧ del≤1000000000) (hc:0≤change ∧ change≤1000000000)
    (h:CostForPrimeState a del change p i keep fresh cut after) :
    (keep=INF ∨ (0≤keep ∧ keep≤1000000000000000)) ∧
    (fresh=INF ∨ (0≤fresh ∧ fresh≤1000000000000000)) ∧
    (cut=INF ∨ (0≤cut ∧ cut≤1000000000000000)) ∧
    (after=INF ∨ (0≤after ∧ after≤1000000000000000)) := by
  refine ⟨dp_cost_bound h.1 (fun c hh => partial_bound hn hd hc hh),
    dp_cost_bound h.2.1 (fun c hh => partial_bound hn hd hc hh),dp_cost_bound h.2.2.1 ?_,dp_cost_bound h.2.2.2 ?_⟩
  · rintro c ⟨l,hl,hli,hh⟩
    exact partial_bound hn hd hc hh
  · rintro c ⟨l,r,hr,hh⟩
    exact partial_bound hn hd hc hh

theorem elem_cost_bound {change p x:Int} (hc:0≤change ∧ change≤1000000000) :
    ElemCost change p x=INF ∨ (0≤ElemCost change p x ∧ ElemCost change p x≤1000000000) := by
  unfold ElemCost
  split_ifs <;> omega
end
end CF09P082
