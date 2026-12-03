import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_assignment_count
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_mask_update
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem assignment_cons {p source role person:Int} {assignments:List (Int×Int)}
    (hs:0≤source ∧ source<Z.pow 2 p) (ha:BoundedAssignmentsMatchMask p source assignments)
    (hr:0≤role ∧ role<p) (hb:Z.testbit source role=false) :
    BoundedAssignmentsMatchMask p (Z.lor source (Z.pow 2 role)) ((role,person)::assignments) := by
  have ht:=mask_add_bit hs hr
  refine ⟨⟨?_,?_⟩,Forall.cons hr ha.2⟩
  · apply List.nodup_cons.mpr
    refine ⟨?_,ha.1.1⟩
    intro hin
    obtain ⟨pair,hpair,he⟩:=List.mem_map.mp hin
    dsimp only at he
    have hpair':(role,pair.2)∈assignments:=by rw [←he]; exact hpair
    have htrue:=(ha.1.2 role hr).mpr ⟨pair.2,hpair'⟩
    rw [hb] at htrue
    cases htrue
  · intro other ho
    by_cases he:other=role
    · subst other
      rw [ht.2.1]
      exact ⟨fun _ => ⟨person,List.mem_cons_self⟩,fun _ => rfl⟩
    · rw [ht.2.2 other ho.1 he,ha.1.2 other ho]
      constructor
      · rintro ⟨q,hq⟩; exact ⟨q,List.mem_cons_of_mem _ hq⟩
      · rintro ⟨q,hq⟩
        rcases List.mem_cons.mp hq with hq | hq
        · have hx:=congrArg Prod.fst hq
          exact False.elim (he hx)
        · exact ⟨q,hq⟩

theorem assignment_remove {p target role person:Int} {before after:List (Int×Int)}
    (hm:0≤target ∧ target<Z.pow 2 p)
    (ha:BoundedAssignmentsMatchMask p target (before++(role,person)::after)) :
    ∃source:Int,(0≤source ∧ source<Z.pow 2 p) ∧ Z.testbit source role=false ∧
      Z.lor source (Z.pow 2 role)=target ∧ BoundedAssignmentsMatchMask p source (before++after) := by
  have hmember:(role,person)∈before++(role,person)::after:=List.mem_append_right _ List.mem_cons_self
  have hr:0≤role ∧ role<p:=Forall.iff_forall_mem.mp ha.2 _ hmember
  have hb:=(ha.1.2 role hr).mpr ⟨person,hmember⟩
  have hx:=mask_remove_bit hm hr hb
  have hnd:(role::(before.map Prod.fst++after.map Prod.fst)).Nodup:=by
    apply List.nodup_middle.mp
    simpa only [List.map_append,List.map_cons] using ha.1.1
  have hnot:=List.nodup_cons.mp hnd
  refine ⟨Z.lxor target (Z.pow 2 role),hx.1,hx.2.1,hx.2.2.1,⟨?_,?_⟩,?_⟩
  · simpa only [List.map_append] using hnot.2
  · intro other ho
    by_cases he:other=role
    · subst other
      rw [hx.2.1]
      constructor
      · intro h; cases h
      · rintro ⟨q,hq⟩
        have hm':role∈(before++after).map Prod.fst:=List.mem_map.mpr ⟨(role,q),hq,rfl⟩
        rw [List.map_append] at hm'
        exact False.elim (hnot.1 hm')
    · rw [hx.2.2.2 other ho.1 he,ha.1.2 other ho]
      constructor
      · rintro ⟨q,hq⟩
        refine ⟨q,?_⟩
        rcases List.mem_append.mp hq with hb | ht
        · exact List.mem_append_left _ hb
        · rcases List.mem_cons.mp ht with ht | ht
          · have hfst:=congrArg Prod.fst ht
            exact False.elim (he hfst)
          · exact List.mem_append_right _ ht
      · rintro ⟨q,hq⟩
        refine ⟨q,?_⟩
        rcases List.mem_append.mp hq with hb | ht
        · exact List.mem_append_left _ hb
        · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
  · apply Forall.iff_forall_mem.mpr
    intro pair hpair
    apply Forall.iff_forall_mem.mp ha.2 pair
    rcases List.mem_append.mp hpair with hb | ht
    · exact List.mem_append_left _ hb
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ ht)
end
end CF09P080
