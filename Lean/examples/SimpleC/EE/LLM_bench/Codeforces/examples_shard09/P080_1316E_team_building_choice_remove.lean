import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_choice_bounds
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_dp_base
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

theorem fold_middle {A:Type} (f:A→Int) (before after:List A) (x:A) :
    ((before++x::after).map f).foldr (·+·) 0=f x+((before++after).map f).foldr (·+·) 0 := by
  induction before with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.cons_append,List.map_cons,List.foldr_cons,ih]
    omega

theorem middle_member {A:Type} {before after:List A} {x y:A} (h:y∈before++after) : y∈before++x::after := by
  rcases List.mem_append.mp h with h | h
  · exact List.mem_append_left _ h
  · exact List.mem_append_right _ (List.mem_cons_of_mem _ h)

theorem processed_without_new {order before after:List Int} {i:Int}
    (hnd:(before++Znth (Zlength order-1-i) order 0::after).Nodup)
    (hall:Forall (ProcessedPerson order (i+1)) (before++Znth (Zlength order-1-i) order 0::after)) :
    Forall (ProcessedPerson order i) (before++after) := by
  have hnot:=(List.nodup_cons.mp (List.nodup_middle.mp hnd)).1
  apply Forall.iff_forall_mem.mpr
  intro x hx
  have hp:=Forall.iff_forall_mem.mp hall x (middle_member hx)
  rcases processed_succ hp with he | hp
  · rw [he] at hx
    exact False.elim (hnot hx)
  · exact hp

theorem processed_without_absent {order selected:List Int} {i:Int}
    (hnot:Znth (Zlength order-1-i) order 0∉selected)
    (hall:Forall (ProcessedPerson order (i+1)) selected) : Forall (ProcessedPerson order i) selected := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  rcases processed_succ (Forall.iff_forall_mem.mp hall x hx) with he | hp
  · rw [he] at hx
    exact False.elim (hnot hx)
  · exact hp

theorem dp_has_choice_live {aud:List Int} {skill:List (List Int)} {order values:List Int} {p k i mask score:Int}
    (hm:0≤mask ∧ mask<Z.pow 2 p) (ht:BoundedTeamDPTable aud skill order p k i values)
    (hc:BoundedTeamPrefixChoice aud skill order p k i mask score) (hs:0≤score) :
    Znth mask values TeamNegInf≠TeamNegInf ∧ score≤Znth mask values TeamNegInf := by
  have hu:=dp_choice_upper hm ht hc
  refine ⟨?_,hu⟩
  intro he
  have hn:=neg_inf_negative
  omega

theorem choice_remove_assigned {aud:List Int} {skill:List (List Int)} {order:List Int}
    {p k i target score role:Int} {before after:List (Int×Int)} {people:List Int}
    (hm:0≤target ∧ target<Z.pow 2 p)
    (hmatch:BoundedAssignmentsMatchMask p target (before++(role,Znth (Zlength order-1-i) order 0)::after))
    (hnd:((before++(role,Znth (Zlength order-1-i) order 0)::after).map Prod.snd++people).Nodup)
    (hproc:Forall (ProcessedPerson order (i+1)) ((before++(role,Znth (Zlength order-1-i) order 0)::after).map Prod.snd++people))
    (hlen:Zlength people=min k (i+1-Zlength (before++(role,Znth (Zlength order-1-i) order 0)::after)))
    (hscore:score=AssignmentScore skill (before++(role,Znth (Zlength order-1-i) order 0)::after)+AudienceScore aud people) :
    ∃source oldscore:Int,(0≤source ∧ source<Z.pow 2 p) ∧ Z.testbit source role=false ∧ Z.lor source (Z.pow 2 role)=target ∧
      BoundedTeamPrefixChoice aud skill order p k i source oldscore ∧
      score=oldscore+Znth role (Znth (Znth (Zlength order-1-i) order 0) skill []) 0 := by
  obtain ⟨source,hs,hbit,ht,hmatch'⟩:=assignment_remove hm hmatch
  let oldscore:=AssignmentScore skill (before++after)+AudienceScore aud people
  have hn:((before.map Prod.snd)++Znth (Zlength order-1-i) order 0::(after.map Prod.snd++people)).Nodup:=by
    simpa only [List.map_append,List.map_cons,List.append_assoc,List.cons_append] using hnd
  have hp:Forall (ProcessedPerson order (i+1)) ((before.map Prod.snd)++Znth (Zlength order-1-i) order 0::(after.map Prod.snd++people)):=by
    simpa only [List.map_append,List.map_cons,List.append_assoc,List.cons_append] using hproc
  refine ⟨source,oldscore,hs,hbit,ht,⟨hs,before++after,people,hmatch',?_,?_,?_,rfl⟩,?_⟩
  · have hh:=(List.nodup_cons.mp (List.nodup_middle.mp hn)).2
    simpa only [List.map_append,List.append_assoc] using hh
  · simpa only [List.map_append,List.append_assoc] using processed_without_new hn hp
  · simp only [Zlength_app,Zlength_cons] at hlen ⊢
    have he:i+1-(Zlength before+(Zlength after+1))=i-(Zlength before+Zlength after):=by omega
    rw [he] at hlen
    exact hlen
  · unfold AssignmentScore at hscore
    rw [fold_middle] at hscore
    dsimp only at hscore
    dsimp only [oldscore,AssignmentScore]
    omega
end
end CF09P080
