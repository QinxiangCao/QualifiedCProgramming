import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_best
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_factor_bounds
namespace CF09P082
open AUXLib
noncomputable section

theorem cut_formula {keep cut del i:Int} (hi:0≤i) (hk:0≤keep) (hd:0≤del) :
    min INF (min cut (if 1≤i then keep else INF)+del)=
      min INF (min (cut+del) (max (keep+del) (INF-i*INF))) := by
  by_cases hh:1≤i
  · rw [if_pos hh,max_eq_left (by unfold INF; omega),min_add_add_right]
  · have he:i=0:=by omega
    rw [if_neg hh,he,zero_mul,sub_zero,←min_add_add_right]
    unfold INF
    omega

theorem after_formula (fresh cut after cost:Int) :
    min INF (min after (min fresh cut)+cost)=min INF (min (min fresh cut+cost) (after+cost)) := by
  rw [min_add_add_right,min_comm after (min fresh cut)]

theorem state_step {a:List Int} {del change p i keep fresh cut after cost:Int}
    (hi:0≤i ∧ i<Zlength a) (hd:0≤del) (hc:0≤change ∧ change≤INF)
    (hk:0≤keep) (he:cost=ElemCost change p (Znth i a 0))
    (h:CostForPrimeState a del change p i keep fresh cut after) :
    CostForPrimeState a del change p (i+1)
      (min INF (keep+cost)) (min INF (fresh+del))
      (min INF (min (cut+del) (max (keep+del) (INF-i*INF))))
      (min INF (min (min fresh cut+cost) (after+cost))) := by
  subst cost
  refine ⟨keep_dp_step hi hd hc h.1,fresh_dp_step hi hd h.2.1,?_,?_⟩
  · rw [←cut_formula hi.1 hk hd]
    exact cut_dp_step hi hd h.1 h.2.2.1
  · rw [←after_formula]
    exact after_dp_step hi hd hc h.2.1 h.2.2.1 h.2.2.2

theorem state_bounds {a:List Int} {del change p i keep fresh cut after:Int}
    (hd:0≤del) (hc:0≤change) (h:CostForPrimeState a del change p i keep fresh cut after) :
    (0≤keep ∧ keep≤INF) ∧ (0≤fresh ∧ fresh≤INF) ∧ (0≤cut ∧ cut≤INF) ∧ (0≤after ∧ after≤INF) := by
  refine ⟨⟨dp_nonnegative h.1 (fun c hc' => partial_nonnegative hd hc hc'),dp_upper h.1⟩,
    ⟨dp_nonnegative h.2.1 (fun c hc' => partial_nonnegative hd hc hc'),dp_upper h.2.1⟩,
    ⟨dp_nonnegative h.2.2.1 ?_,dp_upper h.2.2.1⟩,⟨dp_nonnegative h.2.2.2 ?_,dp_upper h.2.2.2⟩⟩
  · rintro c ⟨l,hl,hli,hplan⟩
    exact partial_nonnegative hd hc hplan
  · rintro c ⟨l,r,hr,hplan⟩
    exact partial_nonnegative hd hc hplan

theorem bounds_forall {a:List Int} (h:∀q:Int,0≤q ∧ q<Zlength a → 2≤Znth q a 0 ∧ Znth q a 0≤1000000000) :
    Forall (fun x => 2≤x) a := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  obtain ⟨q,hq,he⟩:=member_index hx
  have hh:=(h q hq).1
  simpa only [he] using hh
end
end CF09P082
