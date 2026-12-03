import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P082_623B_array_gcd_coverage
import Mathlib.Data.Int.LeastGreatest
namespace CF09P082
open AUXLib MaxMinLib
noncomputable section

theorem dp_exists {S:Int→Prop} (hs:∀c,S c→0≤c) : ∃v:Int,DPValue S v := by
  classical
  by_cases he:∃c,S c
  · obtain ⟨v,hv,hmin⟩:=Int.exists_least_of_bdd ⟨0,hs⟩ he
    by_cases hb:v≤INF
    · exact ⟨v,dp_normal.mpr (Or.inl ⟨hv,hmin,hb⟩)⟩
    · exact ⟨INF,dp_normal.mpr (Or.inr ⟨rfl,fun c hc => le_trans (by omega) (hmin c hc)⟩)⟩
  · exact ⟨INF,dp_empty (fun c hc => he ⟨c,hc⟩)⟩

theorem dp_unique {S:Int→Prop} {v w:Int} (hv:DPValue S v) (hw:DPValue S w) : v=w := by
  have hvb:=dp_upper hv
  have hwb:=dp_upper hw
  rcases dp_normal.mp hv with hv | hv
  · have hwv:=dp_lower hw hv.1
    rcases dp_normal.mp hw with hw | hw
    · have hvw:=hv.2.1 w hw.1; omega
    · omega
  · rcases dp_normal.mp hw with hw | hw
    · have h:=hv.2 w hw.1; omega
    · omega

theorem best_initial (a ps:List Int) (del change:Int) : BestPrefixCost a del change ps 0 INF := by
  apply dp_empty
  rintro c ⟨j,hj,h⟩
  omega

theorem best_step {a ps:List Int} {del change i best v:Int} (hi:0≤i)
    (hb:BestPrefixCost a del change ps i best) (hv:CostForPrime a del change (Znth i ps 0) v) :
    BestPrefixCost a del change ps (i+1) (min best v) := by
  have hs:DPValue (fun c => CostForPrime a del change (Znth i ps 0) c) v:=
    dp_congr (fun c => ⟨fun hc => by simpa only [hc] using hv,fun hc => dp_unique hc hv⟩)
      (dp_singleton v (dp_upper hv))
  apply dp_congr _ (dp_union hb hs)
  intro c
  constructor
  · rintro (⟨j,hj,hc⟩ | hc)
    · exact ⟨j,⟨hj.1,by omega⟩,hc⟩
    · exact ⟨i,⟨hi,by omega⟩,hc⟩
  · rintro ⟨j,hj,hc⟩
    by_cases he:j=i
    · subst j; exact Or.inr hc
    · exact Or.inl ⟨j,⟨hj.1,by omega⟩,hc⟩

theorem coverage_initial (x y:Int) : CandidateCoverage x y (-1) [] := by
  refine ⟨Forall.nil,?_⟩
  intro q e hp he hlt hd
  omega

theorem coverage_step {x y d:Int} {ps fx fy:List Int}
    (hp:CandidateCoverage x y d ps) (hx:AddFactorsResult (x+d) fx) (hy:AddFactorsResult (y+d) fy) :
    CandidateCoverage x y (d+1) (ps++fx++fy) := by
  constructor
  · apply Forall.iff_forall_mem.mpr
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · rcases List.mem_append.mp hq with hq | hq
      · exact Forall.iff_forall_mem.mp hp.1 q hq
      · exact (Forall.iff_forall_mem.mp hx.1 q hq).1
    · exact (Forall.iff_forall_mem.mp hy.1 q hq).1
  · intro q e hq he hlt hd
    by_cases hed:e<d
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (hp.2 q e hq he hed hd))))
    · have heq:e=d:=by omega
      subst e
      rcases hd with hd | hd
      · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (hx.2.1 q hq hd))))
      · exact List.mem_append.mpr (Or.inr (hy.2.1 q hq hd))

theorem first_only_plan {a:List Int} {del change:Int} (hn:0<Zlength a)
    (ha:2≤Znth 0 a 0) : GCDChange a del change ((Zlength a-1)*del) := by
  let x:=Znth 0 a 0
  have he:sublist 0 1 a=[x]:=sublist_single 0 0 a ⟨by omega,hn⟩
  refine ⟨1,Zlength a,[x],[0],[x],⟨⟨by omega,by omega⟩,le_refl _,by omega,?_⟩,?_,?_,?_⟩
  · rw [he,Zsublist_nil a (Zlength a) (Zlength a) (le_refl _),List.append_nil]
  · exact ⟨rfl,Forall.cons (Or.inr (Or.inl rfl)) Forall.nil,by simp only [List.zip_cons_cons,List.zip_nil_left,List.map_cons,List.map_nil,add_zero]⟩
  · refine ⟨x,by omega,⟨by omega,by simp only [ne_eq,List.cons_ne_self,not_false_eq_true],?_⟩⟩
    change x=(Int.gcd x 0:Int)
    simp only [Int.gcd_zero_right,Int.natCast_natAbs,abs_of_nonneg (by omega : 0≤x)]
  · simp only [ChangeCost,Count,List.filter_cons,List.filter_nil]
    norm_num

theorem best_final {a ps:List Int} {del change best:Int}
    (hn:0<Zlength a ∧ Zlength a≤1000000) (hd:0≤del ∧ del≤1000000000) (hc:0≤change)
    (ha:Forall (fun x => 2≤x) a)
    (hcover:CandidateCoverage (Znth 0 a 0) (Znth (Zlength a-1) a 0) 2 ps)
    (hb:BestPrefixCost a del change ps (Zlength ps) best) : Spec del change a best := by
  have hmin:∀cost:Int,GCDChange a del change cost → best≤cost:=by
    intro cost hcost
    obtain ⟨p,hpin,hplan⟩:=gcd_candidate ha hcover hcost
    obtain ⟨j,hj,hjp⟩:=member_index hpin
    obtain ⟨v,hv⟩:=dp_exists (S:=PFeasiblePlan a del change p) (fun c ⟨l,r,hr,h⟩ => partial_nonnegative hd.1 hc h)
    have hbv:=dp_lower hb (show ∃j:Int,(0≤j ∧ j<Zlength ps) ∧ CostForPrime a del change (Znth j ps 0) v from
      ⟨j,hj,by simpa only [hjp] using hv⟩)
    exact le_trans hbv (dp_lower hv hplan)
  have hfirst:=first_only_plan (del:=del) (change:=change) hn.1 (Forall.iff_forall_mem.mp ha _ (nth_member a 0 ⟨by omega,hn.1⟩))
  have hsmall:(Zlength a-1)*del<INF:=by
    have hm:=mul_le_mul_of_nonneg_right (show Zlength a-1≤999999 by omega) hd.1
    unfold INF
    nlinarith
  have hbest:best<INF:=lt_of_le_of_lt (hmin _ hfirst) hsmall
  obtain ⟨j,hj,hprime⟩:=dp_finite hb hbest
  have hge:=Forall.iff_forall_mem.mp hcover.1 _ (nth_member ps j hj)
  have hplan:=dp_finite hprime hbest
  exact ⟨best,⟨feasible_gcd ha hge hplan,fun cost hcost => hmin cost hcost⟩,rfl⟩
end
end CF09P082
