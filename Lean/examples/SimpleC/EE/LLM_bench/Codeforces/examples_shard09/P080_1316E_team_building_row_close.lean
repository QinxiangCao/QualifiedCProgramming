import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_choice_back
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

theorem row_close {aud sorted order:List Int} {skill:List (List Int)} {p k i:Int} {old next:List Int}
    (hp:0≤p ∧ p≤7) (hk:1≤k) (hi:0≤i ∧ i<Zlength order) (ho:order.Nodup)
    (ha:Znth (Zlength sorted-1-i) sorted 0=Znth (Znth (Zlength order-1-i) order 0) aud 0)
    (hpos:1≤Znth (Zlength sorted-1-i) sorted 0)
    (hdom:∀person,ProcessedPerson order i person → Znth (Znth (Zlength order-1-i) order 0) aud 0≤Znth person aud 0)
    (haud:∀person,ProcessedPerson order i person → 0≤Znth person aud 0)
    (hskill:∀role person,0≤role ∧ role<p → ProcessedPerson order i person → 0≤Znth role (Znth person skill []) 0)
    (table:BoundedTeamDPTable aud skill order p k i old)
    (progress:BoundedTeamNextRowProgress sorted order skill p k i old next (Z.pow 2 p)) :
    BoundedTeamDPTable aud skill order p k (i+1) next := by
  intro target ht
  have hforward:=fun score h => transition_to_choice hp hk hi ho ha hpos table (target:=target) (score:=score) h
  have hback:=fun score h => choice_to_transition hp hk hi ho ha hdom haud hskill table (target:=target) (score:=score) h
  rcases progress target ht with hmax | ⟨hv,hn⟩
  · exact Or.inl (max_cofinal hforward hback hmax)
  · right
    refine ⟨hv,?_⟩
    intro score hc
    obtain ⟨value,hv,hle⟩:=hback score hc
    exact hn value hv

theorem sorted_dominance {aud original_order sorted order:List Int} {i:Int}
    (hstate:SortedPeopleState aud original_order sorted order) (hlen:Zlength sorted=Zlength order)
    (hi:0≤i ∧ i<Zlength order) :
    ∀person,ProcessedPerson order i person → Znth (Znth (Zlength order-1-i) order 0) aud 0≤Znth person aud 0 := by
  intro person hp
  rcases hp with ⟨step,hs,he⟩
  have hnew:=(hstate.2.2.2.2 (Zlength order-1-i) ⟨by omega,by omega⟩).2
  have hold:=(hstate.2.2.2.2 (Zlength order-1-step) ⟨by omega,by omega⟩).2
  rw [he,←hold,←hnew]
  exact (mono_nondec_iff_increasing sorted).mpr hstate.2.2.2.1
    (Zlength order-1-i) (Zlength order-1-step) (by omega) (by omega) (by omega)

theorem copy_prefix_step {source dest:List Int} {q:Int} (hq:0≤q ∧ q<Zlength dest)
    (h:BoundedTeamCopyPrefix source dest q) :
    BoundedTeamCopyPrefix source (replace_Znth q (Znth q source TeamNegInf) dest) (q+1) := by
  intro mask hm
  by_cases he:mask=q
  · subst mask; exact Znth_replace_Znth_Same _ _ _ _ hq
  · rw [Znth_replace_Znth_Diff _ _ _ _ _ hq ⟨hm.1,by omega⟩ (Ne.symm he)]
    exact h mask ⟨hm.1,by omega⟩

theorem copy_table {aud:List Int} {skill:List (List Int)} {order source dest:List Int} {p k i cut:Int}
    (hlen:Z.pow 2 p≤cut) (hcopy:BoundedTeamCopyPrefix source dest cut)
    (htable:BoundedTeamDPTable aud skill order p k i source) : BoundedTeamDPTable aud skill order p k i dest := by
  intro mask hm
  rw [hcopy mask ⟨hm.1,by omega⟩]
  exact htable mask hm
end
end CF09P080
