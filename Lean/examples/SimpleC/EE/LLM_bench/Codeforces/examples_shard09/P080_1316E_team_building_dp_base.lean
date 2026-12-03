import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_masks
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_state
namespace CF09P080
open AUXLib SumLib MaxMinLib
noncomputable section

theorem neg_inf_negative : TeamNegInf<0 := by decide

theorem allneg_nth (values:List Int) (cut i d:Int) (hi:0≤i ∧ i<cut) (hc:cut≤Zlength values)
    (hall:AllTeamNegInf (sublist 0 cut values)) : Znth i values d=TeamNegInf := by
  have hl:=slice_length values (lo:=0) (hi:=cut) ⟨by omega,by omega⟩ hc
  have h:=(Forall_Znth _ d (sublist 0 cut values)).mp hall i (by omega)
  rw [Znth_sublist d 0 i cut values (by omega) (by omega),add_zero] at h
  exact h

theorem allneg_extend (values:List Int) (m:Int) (hm:0≤m ∧ m<Zlength values)
    (hall:AllTeamNegInf (sublist 0 m values)) :
    AllTeamNegInf (sublist 0 (m+1) (replace_Znth m TeamNegInf values)) := by
  apply (Forall_Znth _ TeamNegInf _).mpr
  intro i hi
  have hl:=slice_length (replace_Znth m TeamNegInf values) (lo:=0) (hi:=m+1)
    ⟨by omega,by omega⟩ (by rw [Zlength_replace_Znth]; omega)
  rw [Znth_sublist TeamNegInf 0 i (m+1) _ (by omega) (by omega),add_zero]
  by_cases he:i=m
  · subst i; exact Znth_replace_Znth_Same _ _ _ _ hm
  · rw [Znth_replace_Znth_Diff _ _ _ _ _ hm (by omega) (Ne.symm he)]
    exact allneg_nth values m i TeamNegInf ⟨hi.1,by omega⟩ (by omega) hall

theorem empty_processed (order:List Int) (people:List Int) (h:Forall (ProcessedPerson order 0) people) : people=[] := by
  cases people with
  | nil => rfl
  | cons x xs =>
    cases h with
    | cons hx hs => rcases hx with ⟨s,hs,_⟩; omega

theorem choice_zero {aud:List Int} {skill:List (List Int)} {order:List Int} {p k mask score:Int}
    (hp:0≤p) (h:BoundedTeamPrefixChoice aud skill order p k 0 mask score) : mask=0 ∧ score=0 := by
  rcases h with ⟨hm,assignments,people,hmatch,hnd,hproc,hlen,hs⟩
  have he:=empty_processed order _ hproc
  have hap:assignments=[]:=by
    have hla:=congrArg List.length he
    simp only [List.length_append,List.length_map,List.length_nil] at hla
    exact List.length_eq_zero_iff.mp (by omega)
  subst assignments
  simp only [List.map_nil,List.nil_append] at he
  subst people
  refine ⟨mask_zero hp hm ?_,?_⟩
  · intro role hr
    have hb:=hmatch.1.2 role hr
    cases ht:Z.testbit mask role with
    | false => rfl
    | true =>
      obtain ⟨person,hfalse⟩:=hb.mp ht
      cases hfalse
  · exact hs

theorem choice_zero_exists (aud:List Int) (skill:List (List Int)) (order:List Int) (p k:Int)
    (hp:0≤p) (hk:0≤k) : BoundedTeamPrefixChoice aud skill order p k 0 0 0 := by
  refine ⟨⟨le_refl _,pow_positive p hp⟩,[],[],⟨⟨List.nodup_nil,?_⟩,Forall.nil⟩,List.nodup_nil,Forall.nil,?_,rfl⟩
  · intro role hr
    rw [testbit_zero]
    constructor
    · intro h; cases h
    · rintro ⟨person,h⟩; cases h
  · change (0:Int)=min k (0-0)
    rw [sub_self,min_eq_right hk]

theorem dp_initial {aud:List Int} {skill:List (List Int)} {order values:List Int} {p k cut:Int}
    (hp:0≤p) (hk:0≤k) (hpow:Z.pow 2 p≤cut) (hc:cut≤Zlength values)
    (hall:AllTeamNegInf (sublist 0 cut values)) :
    BoundedTeamDPTable aud skill order p k 0 (replace_Znth 0 0 values) := by
  intro mask hm
  have hpos:=pow_positive p hp
  by_cases he:mask=0
  · subst mask
    rw [Znth_replace_Znth_Same _ _ _ _ (by omega)]
    left
    refine ⟨0,⟨choice_zero_exists aud skill order p k hp hk,?_⟩,rfl⟩
    intro score hs
    have hz:=(choice_zero hp hs).2
    dsimp only [id]
    omega
  · right
    constructor
    · rw [Znth_replace_Znth_Diff _ _ _ _ _ (by omega) (by omega) (Ne.symm he)]
      exact allneg_nth values cut mask TeamNegInf ⟨hm.1,by omega⟩ hc hall
    · intro score hs
      exact he (choice_zero hp hs).1

theorem next_row_empty {aud order:List Int} {skill:List (List Int)} {p k processed:Int}
    (old next:List Int) (hlen:Z.pow 2 p≤Zlength next) (hall:AllTeamNegInf (sublist 0 (Z.pow 2 p) next)) :
    BoundedTeamNextRowProgress aud order skill p k processed old next 0 := by
  intro target ht
  right
  refine ⟨allneg_nth next (Z.pow 2 p) target TeamNegInf ht hlen hall,?_⟩
  rintro score ⟨source,source_score,hs,_⟩
  omega
end
end CF09P080
