import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_initial
namespace CF09P082
open AUXLib
noncomputable section

def AdjustmentCost (change:Int) (delta:List Int) : Int := Count (-1) delta*change+Count 1 delta*change
def MoveChoice (x p change cost:Int) : Prop :=
  ∃d:Int,(d = -1 ∨ d=0 ∨ d=1) ∧ p∣x+d ∧ cost=if d=0 then 0 else change
def AdjustmentPlan (kept:List Int) (p change cost:Int) : Prop :=
  ∃delta result:List Int,Adjusted kept delta result ∧ Forall (fun y => p∣y) result ∧ cost=AdjustmentCost change delta

theorem count_cons (x y:Int) (xs:List Int) : Count x (y::xs)=(if y=x then 1 else 0)+Count x xs := by
  by_cases he:y=x <;> simp only [Count,List.filter_cons,he,decide_true,decide_false,ite_true,ite_false,Bool.false_eq_true,Zlength_cons,zero_add] <;> omega

theorem adjustment_cost_cons {change d:Int} {ds:List Int} (hd:d = -1 ∨ d=0 ∨ d=1) :
    AdjustmentCost change (d::ds)=(if d=0 then 0 else change)+AdjustmentCost change ds := by
  rcases hd with hd | hd | hd <;> subst d <;>
    simp only [AdjustmentCost,count_cons] <;> norm_num <;> ring

theorem adjustment_cost_append (change:Int) (xs ys:List Int) :
    AdjustmentCost change (xs++ys)=AdjustmentCost change xs+AdjustmentCost change ys := by
  simp only [AdjustmentCost,count_append]
  ring

theorem adjustment_nil (p change cost:Int) : AdjustmentPlan [] p change cost ↔ cost=0 := by
  constructor
  · rintro ⟨delta,result,ha,hd,hc⟩
    have hl:Zlength delta=0:=ha.1
    have he:=zero_length_nil hl
    subst delta
    simpa only [AdjustmentCost,Count,List.filter_nil,Zlength_nil,zero_mul,zero_add] using hc
  · intro hc
    subst cost
    exact ⟨[],[],⟨rfl,Forall.nil,rfl⟩,Forall.nil,by simp only [AdjustmentCost,Count,List.filter_nil,Zlength_nil,zero_mul,zero_add]⟩

theorem adjustment_cons (x:Int) (xs:List Int) (p change cost:Int) :
    AdjustmentPlan (x::xs) p change cost ↔
      ∃first rest:Int,MoveChoice x p change first ∧ AdjustmentPlan xs p change rest ∧ cost=first+rest := by
  constructor
  · rintro ⟨delta,result,hadj,hdiv,hcost⟩
    cases delta with
    | nil => have hh:=hadj.1; simp only [Zlength_nil,Zlength_cons] at hh; have hlen:=Zlength_nonneg xs; omega
    | cons d ds =>
      rcases hadj with ⟨hlen,hds,hresult⟩
      cases hds with
      | cons hd hds =>
        subst result
        change Forall (fun y => p∣y) ((x+d)::((xs.zip ds).map (fun q => q.1+q.2))) at hdiv
        cases hdiv with
        | cons hdvd htail =>
          refine ⟨(if d=0 then 0 else change),AdjustmentCost change ds,⟨d,hd,hdvd,rfl⟩,?_,?_⟩
          · refine ⟨ds,_,⟨?_,hds,rfl⟩,htail,rfl⟩
            simp only [Zlength_cons] at hlen
            omega
          · rw [hcost,adjustment_cost_cons hd]
  · rintro ⟨first,rest,⟨d,hd,hdvd,hfirst⟩,⟨ds,result,hadj,hdiv,hrest⟩,he⟩
    refine ⟨d::ds,(x+d)::result,⟨?_,Forall.cons hd hadj.2.1,?_⟩,Forall.cons hdvd hdiv,?_⟩
    · simp only [Zlength_cons,hadj.1]
    · simp only [List.zip_cons_cons,List.map_cons,hadj.2.2]
    · rw [adjustment_cost_cons hd,←hfirst,←hrest]
      exact he

theorem adjustment_append (xs ys:List Int) (p change cost:Int) :
    AdjustmentPlan (xs++ys) p change cost ↔
      ∃left right:Int,AdjustmentPlan xs p change left ∧ AdjustmentPlan ys p change right ∧ cost=left+right := by
  induction xs generalizing cost with
  | nil =>
    simp only [List.nil_append,adjustment_nil]
    constructor
    · intro h; exact ⟨0,cost,rfl,h,by omega⟩
    · rintro ⟨left,right,he,h,hs⟩
      have hc:cost=right:=by omega
      rw [hc]
      exact h
  | cons x xs ih =>
    rw [List.cons_append,adjustment_cons]
    constructor
    · rintro ⟨first,rest,hfirst,hrest,hcost⟩
      obtain ⟨left,right,hl,hr,he⟩:=(ih rest).mp hrest
      refine ⟨first+left,right,(adjustment_cons x xs p change _).mpr ⟨first,left,hfirst,hl,rfl⟩,hr,?_⟩
      omega
    · rintro ⟨left,right,hl,hr,hcost⟩
      obtain ⟨first,rest,hfirst,hrest,he⟩:=(adjustment_cons x xs p change left).mp hl
      refine ⟨first,rest+right,hfirst,(ih (rest+right)).mpr ⟨rest,right,hrest,hr,rfl⟩,?_⟩
      omega

theorem adjustment_nonnegative {xs:List Int} {p change cost:Int} (hc:0≤change) (h:AdjustmentPlan xs p change cost) : 0≤cost := by
  rcases h with ⟨delta,result,hadj,hdiv,hcost⟩
  have h1:=(count_bounds (-1) delta).1
  have h2:=(count_bounds 1 delta).1
  rw [hcost]
  unfold AdjustmentCost
  positivity
end
end CF09P082
