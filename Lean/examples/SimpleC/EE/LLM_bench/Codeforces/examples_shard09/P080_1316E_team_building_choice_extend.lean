import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_assignment_update
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_dp_cells
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

theorem dp_live_choice {aud:List Int} {skill:List (List Int)} {order values:List Int} {p k i mask:Int}
    (hm:0≤mask ∧ mask<Z.pow 2 p) (ht:BoundedTeamDPTable aud skill order p k i values)
    (hf:Znth mask values TeamNegInf≠TeamNegInf) :
    BoundedTeamPrefixChoice aud skill order p k i mask (Znth mask values TeamNegInf) := by
  rcases ht mask hm with ⟨score,⟨hc,hu⟩,he⟩ | ⟨he,hn⟩
  · dsimp only [id] at he
    rw [←he]
    exact hc
  · exact False.elim (hf he)

theorem lift_selection (order:List Int) (i:Int) (selected:List Int)
    (h:Forall (ProcessedPerson order i) selected) : Forall (ProcessedPerson order (i+1)) selected := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  exact processed_lift (Forall.iff_forall_mem.mp h x hx)

theorem new_not_selected {order selected:List Int} {i:Int} (hnd:order.Nodup)
    (hi:0≤i ∧ i<Zlength order) (h:Forall (ProcessedPerson order i) selected) :
    Znth (Zlength order-1-i) order 0∉selected := by
  intro hin
  exact processed_not_new hnd hi (Forall.iff_forall_mem.mp h _ hin) rfl

theorem new_processed (order:List Int) {i:Int} (hi:0≤i) :
    ProcessedPerson order (i+1) (Znth (Zlength order-1-i) order 0) := ⟨i,⟨hi,by omega⟩,rfl⟩

theorem choice_audience_extend {aud:List Int} {skill:List (List Int)} {order:List Int} {p k i mask score:Int}
    {assignments:List (Int×Int)} {people:List Int}
    (hm:0≤mask ∧ mask<Z.pow 2 p) (ha:BoundedAssignmentsMatchMask p mask assignments)
    (hnd:(assignments.map Prod.snd++people).Nodup)
    (hp:Forall (ProcessedPerson order i) (assignments.map Prod.snd++people))
    (hlen:Zlength people=min k (i-Zlength assignments)) (hscore:score=AssignmentScore skill assignments+AudienceScore aud people)
    (ho:order.Nodup) (hi:0≤i ∧ i<Zlength order) (hfree:i-Zlength assignments<k) :
    BoundedTeamPrefixChoice aud skill order p k (i+1) mask
      (score+Znth (Znth (Zlength order-1-i) order 0) aud 0) := by
  let newp:=Znth (Zlength order-1-i) order 0
  have hnot:=new_not_selected ho hi hp
  have hlift:=lift_selection order i _ hp
  refine ⟨hm,assignments,newp::people,ha,?_,?_,?_,?_⟩
  · exact List.nodup_middle.mpr (List.nodup_cons.mpr ⟨hnot,hnd⟩)
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Forall.iff_forall_mem.mp hlift x (List.mem_append_left _ hx)
    · rcases List.mem_cons.mp hx with hx | hx
      · subst x; exact new_processed order hi.1
      · exact Forall.iff_forall_mem.mp hlift x (List.mem_append_right _ hx)
  · rw [Zlength_cons,hlen,min_eq_right (by omega),min_eq_right (by omega)]
    omega
  · simp only [AudienceScore,List.map_cons,List.foldr_cons] at *
    dsimp only [newp]
    omega

theorem transition_to_choice {aud sorted order:List Int} {skill:List (List Int)} {p k i target score:Int} {old:List Int}
    (hp:0≤p ∧ p≤7) (hk:1≤k) (hi:0≤i ∧ i<Zlength order) (ho:order.Nodup)
    (ha:Znth (Zlength sorted-1-i) sorted 0=Znth (Znth (Zlength order-1-i) order 0) aud 0)
    (hpos:1≤Znth (Zlength sorted-1-i) sorted 0)
    (table:BoundedTeamDPTable aud skill order p k i old)
    (candidate:TeamTransitionCandidate sorted order skill p k i old (Z.pow 2 p) target score) :
    ∃value,BoundedTeamPrefixChoice aud skill order p k (i+1) target value ∧ score≤value := by
  rcases candidate with ⟨source,sv,hs,hsv,hfinite,hcase⟩
  have oldchoice:BoundedTeamPrefixChoice aud skill order p k i source sv:=by
    rw [hsv]
    exact dp_live_choice hs table (by rw [←hsv]; exact hfinite)
  rcases oldchoice with ⟨hm,assignments,people,hmatch,hnd,hproc,hlen,hscore⟩
  have hlift:=lift_selection order i _ hproc
  have hnot:=new_not_selected ho hi hproc
  rcases hcase with ⟨ht,hv⟩ | ⟨used,hcount,helig,ht,hv⟩ | ⟨role,hr,hbit,ht,hv⟩
  · subst target score
    by_cases hfree:i-Zlength assignments<k
    · refine ⟨sv+Znth (Znth (Zlength order-1-i) order 0) aud 0,?_,by omega⟩
      exact choice_audience_extend hm hmatch hnd hproc hlen hscore ho hi hfree
    · refine ⟨sv,⟨hm,assignments,people,hmatch,hnd,hlift,?_,hscore⟩,le_refl _⟩
      rw [hlen,min_eq_left (by omega),min_eq_left (by omega)]
  · subst target score
    have hc:=assignment_count hp hs hmatch hcount
    refine ⟨sv+Znth (Znth (Zlength order-1-i) order 0) aud 0,?_,by omega⟩
    exact choice_audience_extend hm hmatch hnd hproc hlen hscore ho hi (by omega)
  · subst target score
    let newp:=Znth (Zlength order-1-i) order 0
    refine ⟨sv+Znth role (Znth newp skill []) 0,?_,le_refl _⟩
    refine ⟨mask_set_bounds hs hr,(role,newp)::assignments,people,assignment_cons hs hmatch hr hbit,?_,?_,?_,?_⟩
    · exact List.nodup_cons.mpr ⟨hnot,hnd⟩
    · exact Forall.cons (new_processed order hi.1) hlift
    · rw [Zlength_cons,show i+1-(Zlength assignments+1)=i-Zlength assignments by omega]
      exact hlen
    · simp only [AssignmentScore,List.map_cons,List.foldr_cons] at *
      omega
end
end CF09P080
