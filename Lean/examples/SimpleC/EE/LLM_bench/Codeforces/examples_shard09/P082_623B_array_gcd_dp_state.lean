import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_plan_step
namespace CF09P082
open AUXLib
noncomputable section

theorem dp_guard {S:Int→Prop} {v:Int} (P:Prop) [Decidable P] (h:DPValue S v) :
    DPValue (fun c => P ∧ S c) (if P then v else INF) := by
  by_cases hp:P
  · rw [if_pos hp]
    exact dp_congr (fun c => ⟨fun hc => ⟨hp,hc⟩,And.right⟩) h
  · rw [if_neg hp]
    exact dp_empty (fun c hc => hp hc.1)

theorem fresh_dp_step {a:List Int} {del change p i fresh:Int}
    (hi:0≤i ∧ i<Zlength a) (hd:0≤del)
    (h:DPValue (DPCutFresh a del change p i) fresh) :
    DPValue (DPCutFresh a del change p (i+1)) (min INF (fresh+del)) := by
  apply dp_congr _ (dp_add hd h)
  intro c
  rw [fresh_cost ⟨by omega,by omega⟩]
  constructor
  · rintro ⟨old,ho,he⟩
    have hh:=(fresh_cost ⟨hi.1,by omega⟩).mp ho
    rw [he,hh]; ring
  · intro hc
    refine ⟨i*del,(fresh_cost ⟨hi.1,by omega⟩).mpr rfl,?_⟩
    rw [hc]; ring

theorem cut_dp_step {a:List Int} {del change p i keep cut:Int}
    (hi:0≤i ∧ i<Zlength a) (hd:0≤del)
    (hk:DPValue (DPKeep a del change p i) keep)
    (hc:DPValue (DPCutAfterKeep a del change p i) cut) :
    DPValue (DPCutAfterKeep a del change p (i+1))
      (min INF (min cut (if 1≤i then keep else INF)+del)) := by
  apply dp_congr (fun c => (cut_after_step hi).symm)
  exact dp_add hd (dp_union hc (dp_guard (1≤i) hk))

theorem after_dp_step {a:List Int} {del change p i fresh cut after:Int}
    (hi:0≤i ∧ i<Zlength a) (hd:0≤del) (hc:0≤change ∧ change≤INF)
    (hf:DPValue (DPCutFresh a del change p i) fresh)
    (hcut:DPValue (DPCutAfterKeep a del change p i) cut)
    (ha:DPValue (DPAfter a del change p i) after) :
    DPValue (DPAfter a del change p (i+1))
      (min INF (min after (min fresh cut)+ElemCost change p (Znth i a 0))) := by
  apply dp_congr (fun c => (after_step hi).symm)
  apply dp_sum (dp_union ha (dp_union hf hcut)) (elem_cost_min hc)
  · intro c h
    rcases h with ⟨l,r,hr,hplan⟩ | hplan | ⟨l,hl,hli,hplan⟩
    all_goals exact partial_nonnegative hd hc.1 hplan
  · exact fun c h => move_nonnegative hc.1 h

theorem feasible_states {a:List Int} {del change p c:Int} (hn:0<Zlength a) :
    PFeasiblePlan a del change p c ↔
      DPKeep a del change p (Zlength a) c ∨ DPAfter a del change p (Zlength a) c ∨
        DPCutAfterKeep a del change p (Zlength a) c := by
  constructor
  · rintro ⟨l,r,hlen,hplan⟩
    have hl:=hplan.1
    have hlr:=hplan.2.1
    have hr:=hplan.2.2.1
    by_cases he:r<Zlength a
    · exact Or.inr (Or.inl ⟨l,r,he,hplan⟩)
    · have he:r=Zlength a:=by omega
      subst r
      by_cases hli:l<Zlength a
      · exact Or.inr (Or.inr ⟨l,by omega,hli,hplan⟩)
      · have he:l=Zlength a:=by omega
        subst l
        exact Or.inl hplan
  · rintro (hplan | ⟨l,r,hr,hplan⟩ | ⟨l,hl,hli,hplan⟩)
    · exact ⟨Zlength a,Zlength a,by omega,hplan⟩
    · have hl:=hplan.1
      exact ⟨l,r,by omega,hplan⟩
    · exact ⟨l,Zlength a,by omega,hplan⟩

theorem prime_final {a:List Int} {del change p keep fresh cut after:Int}
    (hn:0<Zlength a) (h:CostForPrimeState a del change p (Zlength a) keep fresh cut after) :
    CostForPrime a del change p (min keep (min after cut)) := by
  exact dp_congr (fun c => (feasible_states hn).symm) (dp_union h.1 (dp_union h.2.2.2 h.2.2.1))
end
end CF09P082
