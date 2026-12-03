import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_minimum
namespace CF09P082
open AUXLib
noncomputable section

theorem count_bounds (x:Int) (xs:List Int) : 0≤Count x xs ∧ Count x xs≤Zlength xs := by
  have hh:=List.length_filter_le (fun y => decide (y=x)) xs
  simp only [Count,Zlength,Int.ofNat_eq_coe]
  omega

theorem count_append (x:Int) (xs ys:List Int) : Count x (xs++ys)=Count x xs+Count x ys := by
  simp only [Count,List.filter_append,Zlength_app]

theorem zero_length_nil {xs:List Int} (h:Zlength xs=0) : xs=[] := by
  apply List.length_eq_zero_iff.mp
  simp only [Zlength,Int.ofNat_eq_coe] at h
  omega

theorem partial_zero (a:List Int) (del change p c:Int) : PartialPlanCost a del change p 0 0 0 c ↔ c=0 := by
  constructor
  · rintro ⟨hl,hlr,hr,hi,delta,result,hadj,hdiv,hc⟩
    have hlen:=hadj.1
    change Zlength delta=0 at hlen
    have hd:=zero_length_nil hlen
    subst delta
    simpa only [ChangeCost,Count,List.filter_nil,Zlength_nil,sub_self,zero_mul,zero_add] using hc
  · intro hc
    subst c
    refine ⟨by omega,by omega,by omega,Zlength_nonneg a,[],[],?_,Forall.nil,?_⟩
    · exact ⟨rfl,Forall.nil,rfl⟩
    · simp only [ChangeCost,Count,List.filter_nil,Zlength_nil,sub_self,zero_mul,zero_add]

theorem initial_state (a:List Int) (del change p:Int) : CostForPrimeState a del change p 0 0 0 INF INF := by
  have hz:DPValue (fun c => c=0) 0:=dp_singleton 0 (by decide)
  refine ⟨dp_congr (fun c => (partial_zero a del change p c).symm) hz,
    dp_congr (fun c => (partial_zero a del change p c).symm) hz,?_,?_⟩
  · apply dp_empty
    rintro c ⟨l,hl,hlt,hplan⟩
    omega
  · apply dp_empty
    rintro c ⟨l,r,hr,hplan⟩
    have hl:=hplan.1
    have hlr:=hplan.2.1
    omega

theorem elem_cost_cases (change p x:Int) (hx:2≤x) :
    (Z.rem x p=0 → ElemCost change p x=0) ∧
    (Z.rem x p≠0 → Z.rem (x-1) p=0 → ElemCost change p x=change) ∧
    (Z.rem x p≠0 → Z.rem (x-1) p≠0 → Z.rem (x+1) p=0 → ElemCost change p x=change) ∧
    (Z.rem x p≠0 → Z.rem (x-1) p≠0 → Z.rem (x+1) p≠0 → ElemCost change p x=INF) := by
  have h0:Z.rem x p=x%p:=Int.tmod_eq_emod_of_nonneg (by omega)
  have h1:Z.rem (x-1) p=(x-1)%p:=Int.tmod_eq_emod_of_nonneg (by omega)
  have h2:Z.rem (x+1) p=(x+1)%p:=Int.tmod_eq_emod_of_nonneg (by omega)
  rw [h0,h1,h2]
  refine ⟨?_,?_,?_,?_⟩
  · intro h; simp only [ElemCost,h,ite_true]
  · intro h0 h1; simp only [ElemCost,h0,ite_false,h1,true_or,ite_true]
  · intro h0 h1 h2; simp only [ElemCost,h0,ite_false,h1,h2,false_or,ite_true]
  · intro h0 h1 h2; simp only [ElemCost,h0,ite_false,h1,h2,or_self]
end
end CF09P082
