import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_recurrence
namespace CF09P082
open AUXLib
noncomputable section

theorem partial_extend {a:List Int} {del change p i l r c:Int}
    (hl:0≤l ∧ l≤r) (hr:r≤i) (hi:i<Zlength a) :
    PartialPlanCost a del change p (i+1) l r c ↔
      ∃old step:Int,PartialPlanCost a del change p i l r old ∧
        MoveChoice (Znth i a 0) p change step ∧ c=old+step := by
  rw [partial_plan_adjustment,slice_snoc ⟨by omega,hr⟩ hi,←List.append_assoc]
  simp only [adjustment_append (sublist 0 l a++sublist r i a) [Znth i a 0] p change]
  constructor
  · rintro ⟨_,_,_,_,v,⟨left,right,hlef,hright,he⟩,hc⟩
    refine ⟨(r-l)*del+left,right,partial_plan_adjustment.mpr
      ⟨hl.1,hl.2,hr,by omega,left,hlef,rfl⟩,(adjustment_single _ _ _ _).mp hright,?_⟩
    omega
  · rintro ⟨old,step,hold,hstep,hc⟩
    obtain ⟨_,_,_,_,v,hv,he⟩:=partial_plan_adjustment.mp hold
    exact ⟨hl.1,hl.2,by omega,by omega,v+step,
      ⟨v,step,hv,(adjustment_single _ _ _ _).mpr hstep,rfl⟩,by omega⟩

theorem partial_cut {a:List Int} {del change p i l c:Int}
    (hl:0≤l ∧ l≤i) (hi:i<Zlength a) :
    PartialPlanCost a del change p (i+1) l (i+1) c ↔
      ∃old:Int,PartialPlanCost a del change p i l i old ∧ c=old+del := by
  rw [partial_plan_adjustment,Zsublist_nil a (i+1) (i+1) (by omega),List.append_nil]
  constructor
  · rintro ⟨_,_,_,_,v,hv,hc⟩
    refine ⟨(i-l)*del+v,partial_plan_adjustment.mpr ?_,?_⟩
    · refine ⟨hl.1,hl.2,le_refl _,by omega,v,?_,rfl⟩
      simpa only [Zsublist_nil a i i (by omega),List.append_nil] using hv
    · rw [hc]; ring
  · rintro ⟨old,hold,he⟩
    obtain ⟨_,_,_,_,v,hv,hc⟩:=partial_plan_adjustment.mp hold
    refine ⟨hl.1,by omega,le_refl _,by omega,v,?_,?_⟩
    · simpa only [Zsublist_nil a i i (by omega),List.append_nil] using hv
    · rw [he,hc]; ring

theorem cut_after_step {a:List Int} {del change p i c:Int} (hi:0≤i ∧ i<Zlength a) :
    DPCutAfterKeep a del change p (i+1) c ↔
      ∃old:Int,(DPCutAfterKeep a del change p i old ∨ (1≤i ∧ DPKeep a del change p i old)) ∧ c=old+del := by
  constructor
  · rintro ⟨l,hl,hli,hplan⟩
    obtain ⟨old,ho,he⟩:=(partial_cut ⟨by omega,by omega⟩ hi.2).mp hplan
    refine ⟨old,?_,he⟩
    by_cases h:l<i
    · exact Or.inl ⟨l,hl,h,ho⟩
    · have heq:l=i:=by omega
      subst l
      exact Or.inr ⟨hl,ho⟩
  · rintro ⟨old,ho,he⟩
    rcases ho with ⟨l,hl,hli,hplan⟩ | ⟨hip,hplan⟩
    · exact ⟨l,hl,by omega,(partial_cut ⟨by omega,by omega⟩ hi.2).mpr ⟨old,hplan,he⟩⟩
    · exact ⟨i,hip,by omega,(partial_cut ⟨hi.1,le_refl _⟩ hi.2).mpr ⟨old,hplan,he⟩⟩

theorem keep_after {a:List Int} {del change p i c:Int} (hi:0<i)
    (h:DPKeep a del change p i c) : DPAfter a del change p i c := by
  have hn:i≤Zlength a:=h.2.2.2.1
  have ha:=(keep_adjustment ⟨by omega,hn⟩).mp h
  refine ⟨0,0,hi,partial_plan_adjustment.mpr ⟨by omega,le_refl _,by omega,hn,c,?_,?_⟩⟩
  · simpa only [Zsublist_nil a 0 0 (by omega),List.nil_append] using ha
  · ring

theorem after_step {a:List Int} {del change p i c:Int} (hi:0≤i ∧ i<Zlength a) :
    DPAfter a del change p (i+1) c ↔
      ∃old step:Int,(DPAfter a del change p i old ∨ DPCutFresh a del change p i old ∨ DPCutAfterKeep a del change p i old) ∧
        MoveChoice (Znth i a 0) p change step ∧ c=old+step := by
  constructor
  · rintro ⟨l,r,hr,hplan⟩
    have hl:0≤l ∧ l≤r:=⟨hplan.1,hplan.2.1⟩
    obtain ⟨old,step,ho,hs,he⟩:=(partial_extend hl (by omega) hi.2).mp hplan
    refine ⟨old,step,?_,hs,he⟩
    by_cases hri:r<i
    · exact Or.inl ⟨l,r,hri,ho⟩
    · have hre:r=i:=by omega
      subst r
      by_cases hl0:l=0
      · subst l; exact Or.inr (Or.inl ho)
      · by_cases hli:l<i
        · exact Or.inr (Or.inr ⟨l,by omega,hli,ho⟩)
        · have hle:l=i:=by omega
          subst l
          exact Or.inl (keep_after (by omega) ho)
  · rintro ⟨old,step,ho,hs,he⟩
    rcases ho with ⟨l,r,hr,hplan⟩ | hplan | ⟨l,hl,hli,hplan⟩
    · exact ⟨l,r,by omega,(partial_extend ⟨hplan.1,hplan.2.1⟩ (by omega) hi.2).mpr ⟨old,step,hplan,hs,he⟩⟩
    · exact ⟨0,i,by omega,(partial_extend ⟨by omega,hi.1⟩ (le_refl _) hi.2).mpr ⟨old,step,hplan,hs,he⟩⟩
    · exact ⟨l,i,by omega,(partial_extend ⟨by omega,by omega⟩ (le_refl _) hi.2).mpr ⟨old,step,hplan,hs,he⟩⟩
end
end CF09P082
