import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_move
namespace CF09P082
open AUXLib
noncomputable section

theorem dp_sum {S T:Int→Prop} {a b:Int} (ha:DPValue S a) (hb:DPValue T b)
    (hs:∀c,S c→0≤c) (ht:∀c,T c→0≤c) :
    DPValue (fun c => ∃x y:Int,S x ∧ T y ∧ c=x+y) (min INF (a+b)) := by
  have ha0:=dp_nonnegative ha hs
  have hb0:=dp_nonnegative hb ht
  apply dp_normal.mpr
  by_cases h:INF≤a+b
  · rw [min_eq_left h]
    right
    refine ⟨rfl,?_⟩
    rintro c ⟨x,y,hx,hy,he⟩
    have hxa:=dp_lower ha hx
    have hyb:=dp_lower hb hy
    omega
  · rw [min_eq_right (by omega)]
    left
    refine ⟨⟨a,b,dp_finite ha (by omega),dp_finite hb (by omega),rfl⟩,?_,by omega⟩
    rintro c ⟨x,y,hx,hy,he⟩
    have hxa:=dp_lower ha hx
    have hyb:=dp_lower hb hy
    omega

theorem keep_adjustment {a:List Int} {del change p i c:Int} (hi:0≤i ∧ i≤Zlength a) :
    DPKeep a del change p i c ↔ AdjustmentPlan (sublist 0 i a) p change c := by
  unfold DPKeep
  rw [partial_plan_adjustment,Zsublist_nil a i i (by omega),List.append_nil]
  simp only [sub_self,zero_mul,zero_add]
  constructor
  · rintro ⟨_,_,_,_,v,hv,he⟩
    simpa only [he] using hv
  · intro h
    exact ⟨hi.1,le_refl _,le_refl _,hi.2,c,h,rfl⟩

theorem fresh_cost {a:List Int} {del change p i c:Int} (hi:0≤i ∧ i≤Zlength a) :
    DPCutFresh a del change p i c ↔ c=i*del := by
  unfold DPCutFresh
  rw [partial_plan_adjustment,Zsublist_nil a 0 0 (by omega),
    Zsublist_nil a i i (by omega),List.nil_append,sub_zero]
  constructor
  · rintro ⟨_,_,_,_,v,hv,he⟩
    have hz:=(adjustment_nil p change v).mp hv
    omega
  · intro he
    exact ⟨by omega,hi.1,le_refl _,hi.2,0,(adjustment_nil p change 0).mpr rfl,by omega⟩

theorem slice_snoc {a:List Int} {l i:Int} (hl:0≤l ∧ l≤i) (hi:i<Zlength a) :
    sublist l (i+1) a=sublist l i a++[Znth i a 0] := by
  rw [sublist_split l (i+1) i a hl ⟨by omega,by omega⟩,sublist_single 0 i a ⟨by omega,hi⟩]

theorem adjustment_single (x p change c:Int) :
    AdjustmentPlan [x] p change c ↔ MoveChoice x p change c := by
  rw [adjustment_cons]
  constructor
  · rintro ⟨v,w,hv,hw,he⟩
    have hz:=(adjustment_nil p change w).mp hw
    have he':c=v:=by omega
    simpa only [he'] using hv
  · intro h
    exact ⟨c,0,h,(adjustment_nil p change 0).mpr rfl,by omega⟩

theorem keep_step {a:List Int} {del change p i c:Int} (hi:0≤i ∧ i<Zlength a) :
    DPKeep a del change p (i+1) c ↔
      ∃old step:Int,DPKeep a del change p i old ∧ MoveChoice (Znth i a 0) p change step ∧ c=old+step := by
  rw [keep_adjustment ⟨by omega,by omega⟩,slice_snoc ⟨by omega,by omega⟩ hi.2,adjustment_append]
  constructor
  · rintro ⟨old,step,ho,hs,he⟩
    exact ⟨old,step,(keep_adjustment ⟨hi.1,by omega⟩).mpr ho,(adjustment_single _ _ _ _).mp hs,he⟩
  · rintro ⟨old,step,ho,hs,he⟩
    exact ⟨old,step,(keep_adjustment ⟨hi.1,by omega⟩).mp ho,(adjustment_single _ _ _ _).mpr hs,he⟩

theorem partial_nonnegative {a:List Int} {del change p i l r c:Int}
    (hd:0≤del) (hc:0≤change) (h:PartialPlanCost a del change p i l r c) : 0≤c := by
  obtain ⟨hl,hlr,hr,hi,v,hv,he⟩:=partial_plan_adjustment.mp h
  have hv0:=adjustment_nonnegative hc hv
  have hm:=mul_nonneg (show 0≤r-l by omega) hd
  omega

theorem keep_dp_step {a:List Int} {del change p i keep:Int}
    (hi:0≤i ∧ i<Zlength a) (hd:0≤del) (hc:0≤change ∧ change≤INF)
    (h:DPValue (DPKeep a del change p i) keep) :
    DPValue (DPKeep a del change p (i+1)) (min INF (keep+ElemCost change p (Znth i a 0))) := by
  apply dp_congr (fun c => (keep_step hi).symm)
  exact dp_sum h (elem_cost_min hc) (fun c h => partial_nonnegative hd hc.1 h)
    (fun c h => move_nonnegative hc.1 h)
end
end CF09P082
