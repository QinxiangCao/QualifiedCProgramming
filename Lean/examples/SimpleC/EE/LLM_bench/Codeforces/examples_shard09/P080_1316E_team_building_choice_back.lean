import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_choice_remove
namespace CF09P080
open AUXLib SumLib MaxMinLib
noncomputable section

theorem choice_to_transition {aud sorted order:List Int} {skill:List (List Int)} {p k i target score:Int} {old:List Int}
    (hp:0≤p ∧ p≤7) (hk:1≤k) (hi:0≤i ∧ i<Zlength order) (ho:order.Nodup)
    (ha:Znth (Zlength sorted-1-i) sorted 0=Znth (Znth (Zlength order-1-i) order 0) aud 0)
    (hdom:∀person,ProcessedPerson order i person → Znth (Znth (Zlength order-1-i) order 0) aud 0≤Znth person aud 0)
    (haud:∀person,ProcessedPerson order i person → 0≤Znth person aud 0)
    (hskill:∀role person,0≤role ∧ role<p → ProcessedPerson order i person → 0≤Znth role (Znth person skill []) 0)
    (table:BoundedTeamDPTable aud skill order p k i old)
    (choice:BoundedTeamPrefixChoice aud skill order p k (i+1) target score) :
    ∃value,TeamTransitionCandidate sorted order skill p k i old (Z.pow 2 p) target value ∧ score≤value := by
  classical
  rcases choice with ⟨hm,assignments,people,hmatch,hnd,hproc,hlen,hscore⟩
  let newp:=Znth (Zlength order-1-i) order 0
  by_cases hass:newp∈assignments.map Prod.snd
  · obtain ⟨pair,hpair,he⟩:=List.mem_map.mp hass
    have hpair':(pair.1,newp)∈assignments:=by rw [←he]; exact hpair
    obtain ⟨before,after,heq⟩:=List.mem_iff_append.mp hpair'
    subst assignments
    obtain ⟨source,os,hs,hbit,ht,hc,hsco⟩:=choice_remove_assigned hm hmatch hnd hproc hlen hscore
    have hlive:=dp_has_choice_live hs table hc (choice_nonnegative haud hskill hc)
    have hr:0≤pair.1 ∧ pair.1<p:=Forall.iff_forall_mem.mp hmatch.2 (pair.1,newp) List.mem_append_cons_self
    change score=os+Znth pair.1 (Znth newp skill []) 0 at hsco
    refine ⟨Znth source old TeamNegInf+Znth pair.1 (Znth newp skill []) 0,?_,by omega⟩
    exact ⟨source,Znth source old TeamNegInf,hs,rfl,hlive.1,Or.inr (Or.inr ⟨pair.1,hr,hbit,ht.symm,rfl⟩)⟩
  · by_cases haudience:newp∈people
    · obtain ⟨before,after,heq⟩:=List.mem_iff_append.mp haudience
      subst people
      have hn:((assignments.map Prod.snd++before)++newp::after).Nodup:=by simpa only [List.append_assoc] using hnd
      have hpr:Forall (ProcessedPerson order (i+1)) ((assignments.map Prod.snd++before)++newp::after):=by
        simpa only [List.append_assoc] using hproc
      have hnold:(assignments.map Prod.snd++(before++after)).Nodup:=by
        simpa only [List.append_assoc] using (List.nodup_cons.mp (List.nodup_middle.mp hn)).2
      have hprold:Forall (ProcessedPerson order i) (assignments.map Prod.snd++(before++after)):=by
        simpa only [List.append_assoc] using processed_without_new hn hpr
      have hsc:score=AssignmentScore skill assignments+Znth newp aud 0+AudienceScore aud (before++after):=by
        unfold AudienceScore at hscore ⊢
        rw [fold_middle] at hscore
        omega
      by_cases hfree:i-Zlength assignments<k
      · let os:=AssignmentScore skill assignments+AudienceScore aud (before++after)
        have hc:BoundedTeamPrefixChoice aud skill order p k i target os:=by
          refine ⟨hm,assignments,before++after,hmatch,hnold,hprold,?_,rfl⟩
          rw [min_eq_right (by omega)]
          rw [min_eq_right (by omega),Zlength_app,Zlength_cons] at hlen
          rw [Zlength_app]
          omega
        have hlive:=dp_has_choice_live hm table hc (choice_nonnegative haud hskill hc)
        let used:=BitSum target (Zrange 0 32)
        have hcount:BitCount target used:=rfl
        have hused:=assignment_count hp hm hmatch hcount
        refine ⟨Znth target old TeamNegInf+Znth (Zlength sorted-1-i) sorted 0,?_,?_⟩
        · exact ⟨target,Znth target old TeamNegInf,hm,rfl,hlive.1,Or.inr (Or.inl ⟨used,hcount,by omega,rfl,rfl⟩)⟩
        · dsimp only [os] at hlive
          change Znth (Zlength sorted-1-i) sorted 0=Znth newp aud 0 at ha
          omega
      · have hlenold:Zlength (assignments.map Prod.snd++(before++after))<i:=by
          rw [min_eq_left (by omega),Zlength_app,Zlength_cons] at hlen
          simp only [Zlength,List.length_append,List.length_map,Int.ofNat_eq_coe,Nat.cast_add] at hlen ⊢
          change ¬i-Zlength assignments<k at hfree
          simp only [Zlength,Int.ofNat_eq_coe] at hfree
          omega
        obtain ⟨replacement,hr,hnot⟩:=processed_missing ho ⟨hi.1,by omega⟩ hlenold
        have hnr:(assignments.map Prod.snd++replacement::(before++after)).Nodup:=
          List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hnot,hnold⟩)
        have hprr:Forall (ProcessedPerson order i) (assignments.map Prod.snd++replacement::(before++after)):=by
          apply Forall.iff_forall_mem.mpr
          intro x hx
          rcases List.mem_append.mp hx with hx | hx
          · exact Forall.iff_forall_mem.mp hprold x (List.mem_append_left _ hx)
          · rcases List.mem_cons.mp hx with he | hx
            · subst x; exact hr
            · exact Forall.iff_forall_mem.mp hprold x (List.mem_append_right _ hx)
        let os:=AssignmentScore skill assignments+AudienceScore aud (replacement::(before++after))
        have hc:BoundedTeamPrefixChoice aud skill order p k i target os:=by
          refine ⟨hm,assignments,replacement::(before++after),hmatch,hnr,hprr,?_,rfl⟩
          rw [min_eq_left (by omega),Zlength_cons,Zlength_app]
          rw [min_eq_left (by omega),Zlength_app,Zlength_cons] at hlen
          omega
        have hlive:=dp_has_choice_live hm table hc (choice_nonnegative haud hskill hc)
        refine ⟨Znth target old TeamNegInf,⟨target,Znth target old TeamNegInf,hm,rfl,hlive.1,Or.inl ⟨rfl,rfl⟩⟩,?_⟩
        have hrep:=hdom replacement hr
        change Znth newp aud 0≤Znth replacement aud 0 at hrep
        dsimp only [os,AudienceScore] at hlive
        simp only [List.map_cons,List.foldr_cons] at hlive
        change score=AssignmentScore skill assignments+Znth newp aud 0+((before++after).map (fun p => Znth p aud 0)).foldr (·+·) 0 at hsc
        omega
    · have hnot:newp∉assignments.map Prod.snd++people:=by
        intro hx
        exact (List.mem_append.mp hx).elim hass haudience
      have hprold:=processed_without_absent hnot hproc
      have hsat:k≤i-Zlength assignments:=by
        by_contra hn
        have hcard:=processed_selection_card hi.1 hnd hprold
        rw [min_eq_right (by omega)] at hlen
        have hla:Zlength (assignments.map Prod.snd)=Zlength assignments:=by simp only [Zlength,List.length_map]
        rw [Zlength_app,hla] at hcard
        omega
      have hc:BoundedTeamPrefixChoice aud skill order p k i target score:=by
        refine ⟨hm,assignments,people,hmatch,hnd,hprold,?_,hscore⟩
        rw [hlen,min_eq_left (by omega),min_eq_left hsat]
      have hlive:=dp_has_choice_live hm table hc (choice_nonnegative haud hskill hc)
      exact ⟨Znth target old TeamNegInf,⟨target,Znth target old TeamNegInf,hm,rfl,hlive.1,Or.inl ⟨rfl,rfl⟩⟩,hlive.2⟩
end
end CF09P080
