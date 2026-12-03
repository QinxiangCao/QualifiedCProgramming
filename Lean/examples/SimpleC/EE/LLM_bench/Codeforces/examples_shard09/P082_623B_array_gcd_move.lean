import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_adjustment
namespace CF09P082
open AUXLib
noncomputable section

theorem move_nonnegative {x p change cost:Int} (hc:0≤change) (h:MoveChoice x p change cost) : 0≤cost := by
  rcases h with ⟨d,hd,hdiv,he⟩
  split at he <;> omega

theorem move_bound {x p change cost:Int} (hc:0≤change) (h:MoveChoice x p change cost) : cost≤change := by
  rcases h with ⟨d,hd,hdiv,he⟩
  split at he <;> omega

theorem move_without_zero {x p change cost:Int} (hx:¬p∣x) (h:MoveChoice x p change cost) : cost=change := by
  rcases h with ⟨d,hd,hdiv,he⟩
  have hd0:d≠0:=by intro hz; subst d; simp only [add_zero] at hdiv; exact hx hdiv
  simpa only [hd0,ite_false] using he

theorem elem_cost_min {x p change:Int} (hc:0≤change ∧ change≤INF) : DPValue (MoveChoice x p change) (ElemCost change p x) := by
  by_cases h0:x%p=0
  · have hd:p∣x:=Int.dvd_iff_emod_eq_zero.mpr h0
    rw [ElemCost,if_pos h0]
    apply dp_normal.mpr
    left
    refine ⟨⟨0,Or.inr (Or.inl rfl),by simpa only [add_zero] using hd,by simp only [ite_true]⟩,
      fun c h => move_nonnegative hc.1 h,by decide⟩
  · have hn:¬p∣x:=fun h => h0 (Int.dvd_iff_emod_eq_zero.mp h)
    rw [ElemCost,if_neg h0]
    by_cases hm:(x-1)%p=0
    · rw [if_pos (Or.inl hm)]
      apply dp_normal.mpr
      left
      refine ⟨⟨-1,Or.inl rfl,?_,by simp only [show (-1:Int)≠0 by omega,ite_false]⟩,?_,hc.2⟩
      · simpa only [sub_eq_add_neg] using Int.dvd_iff_emod_eq_zero.mpr hm
      · intro c h; rw [move_without_zero hn h]
    · by_cases hp:(x+1)%p=0
      · rw [if_pos (Or.inr hp)]
        apply dp_normal.mpr
        left
        refine ⟨⟨1,Or.inr (Or.inr rfl),Int.dvd_iff_emod_eq_zero.mpr hp,by simp only [show (1:Int)≠0 by omega,ite_false]⟩,?_,hc.2⟩
        intro c h; rw [move_without_zero hn h]
      · rw [if_neg (by tauto)]
        apply dp_empty
        rintro c ⟨d,hd,hdiv,he⟩
        rcases hd with hd | hd | hd <;> subst d
        · exact hm (Int.dvd_iff_emod_eq_zero.mp (by simpa only [sub_eq_add_neg] using hdiv))
        · exact hn (by simpa only [add_zero] using hdiv)
        · exact hp (Int.dvd_iff_emod_eq_zero.mp hdiv)

theorem adjustment_bound {xs:List Int} {p change cost:Int} (hc:0≤change) (h:AdjustmentPlan xs p change cost) : cost≤Zlength xs*change := by
  induction xs generalizing cost with
  | nil => have he:=(adjustment_nil p change cost).mp h; rw [he,Zlength_nil,zero_mul]
  | cons x xs ih =>
    obtain ⟨first,rest,hfirst,hrest,he⟩:=(adjustment_cons x xs p change cost).mp h
    have hf:=move_bound hc hfirst
    have hr:=ih hrest
    rw [Zlength_cons]
    nlinarith

theorem partial_plan_adjustment {a:List Int} {del change p i l r c:Int} :
    PartialPlanCost a del change p i l r c ↔
      0≤l ∧ l≤r ∧ r≤i ∧ i≤Zlength a ∧
      ∃keptCost:Int,AdjustmentPlan (sublist 0 l a++sublist r i a) p change keptCost ∧ c=(r-l)*del+keptCost := by
  constructor
  · rintro ⟨hl,hlr,hri,hi,delta,result,ha,hd,hc⟩
    refine ⟨hl,hlr,hri,hi,AdjustmentCost change delta,⟨delta,result,ha,hd,rfl⟩,?_⟩
    rw [hc]
    unfold ChangeCost AdjustmentCost
    ring
  · rintro ⟨hl,hlr,hri,hi,keptCost,⟨delta,result,ha,hd,hcost⟩,hc⟩
    refine ⟨hl,hlr,hri,hi,delta,result,ha,hd,?_⟩
    rw [hc,hcost]
    unfold ChangeCost AdjustmentCost
    ring
end
end CF09P082
