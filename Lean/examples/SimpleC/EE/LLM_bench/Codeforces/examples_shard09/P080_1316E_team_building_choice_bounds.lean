import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_choice_extend
namespace CF09P080
open AUXLib MaxMinLib
noncomputable section

theorem fold_map_bounds {A:Type} (f:A→Int) (l:List A) (b:Int)
    (h:∀x∈l,0≤f x ∧ f x≤b) : 0≤(l.map f).foldr (·+·) 0 ∧ (l.map f).foldr (·+·) 0≤Zlength l*b := by
  induction l with
  | nil => simp only [List.map_nil,List.foldr_nil,Zlength_nil,zero_mul,le_refl,and_self]
  | cons x xs ih =>
    have hx:=h x List.mem_cons_self
    have hs:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.foldr_cons,Zlength_cons]
    constructor <;> nlinarith

theorem choice_bounds {aud:List Int} {skill:List (List Int)} {order:List Int} {p k i mask score:Int}
    (hi:0≤i)
    (haud:∀person,ProcessedPerson order i person → 0≤Znth person aud 0 ∧ Znth person aud 0≤1000000000)
    (hskill:∀role person,0≤role ∧ role<p → ProcessedPerson order i person →
      0≤Znth role (Znth person skill []) 0 ∧ Znth role (Znth person skill []) 0≤1000000000)
    (hc:BoundedTeamPrefixChoice aud skill order p k i mask score) : 0≤score ∧ score≤i*1000000000 := by
  rcases hc with ⟨hm,assignments,people,hmatch,hnd,hproc,hlen,hscore⟩
  have hr:0≤AssignmentScore skill assignments ∧ AssignmentScore skill assignments≤Zlength assignments*1000000000:=by
    apply fold_map_bounds
    intro pair hpair
    apply hskill pair.1 pair.2 (Forall.iff_forall_mem.mp hmatch.2 pair hpair)
    apply Forall.iff_forall_mem.mp hproc pair.2
    exact List.mem_append_left _ (List.mem_map.mpr ⟨pair,hpair,rfl⟩)
  have ha:0≤AudienceScore aud people ∧ AudienceScore aud people≤Zlength people*1000000000:=by
    apply fold_map_bounds
    intro person hperson
    exact haud person (Forall.iff_forall_mem.mp hproc person (List.mem_append_right _ hperson))
  have hcard:=processed_selection_card hi hnd hproc
  have hlength:Zlength (assignments.map Prod.snd)=Zlength assignments:=by simp only [Zlength,List.length_map]
  rw [Zlength_app,hlength] at hcard
  omega

theorem choice_nonnegative {aud:List Int} {skill:List (List Int)} {order:List Int} {p k i mask score:Int}
    (haud:∀person,ProcessedPerson order i person → 0≤Znth person aud 0)
    (hskill:∀role person,0≤role ∧ role<p → ProcessedPerson order i person → 0≤Znth role (Znth person skill []) 0)
    (hc:BoundedTeamPrefixChoice aud skill order p k i mask score) : 0≤score := by
  have nonneg:∀{A:Type},∀(l:List A) (f:A→Int),(∀x∈l,0≤f x) → 0≤(l.map f).foldr (·+·) 0:=by
    intro A l f h
    induction l with
    | nil => exact le_refl _
    | cons x xs ih =>
      have hx:=h x List.mem_cons_self
      have hs:=ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      change 0≤f x+(xs.map f).foldr (·+·) 0
      omega
  rcases hc with ⟨hm,assignments,people,hmatch,hnd,hproc,hlen,hscore⟩
  have hr:0≤AssignmentScore skill assignments:=by
    apply nonneg
    intro pair hpair
    apply hskill pair.1 pair.2 (Forall.iff_forall_mem.mp hmatch.2 pair hpair)
    exact Forall.iff_forall_mem.mp hproc pair.2 (List.mem_append_left _ (List.mem_map.mpr ⟨pair,hpair,rfl⟩))
  have ha:0≤AudienceScore aud people:=by
    apply nonneg
    intro person hperson
    exact haud person (Forall.iff_forall_mem.mp hproc person (List.mem_append_right _ hperson))
  omega

theorem dp_choice_upper {aud:List Int} {skill:List (List Int)} {order values:List Int} {p k i mask score:Int}
    (hm:0≤mask ∧ mask<Z.pow 2 p) (ht:BoundedTeamDPTable aud skill order p k i values)
    (hc:BoundedTeamPrefixChoice aud skill order p k i mask score) : score≤Znth mask values TeamNegInf :=
  maxcell_upper (ht mask hm) hc

theorem max_cofinal {P Q:Int→Prop} {value:Int}
    (hpq:∀p,P p → ∃q,Q q ∧ p≤q) (hqp:∀q,Q q → ∃p,P p ∧ q≤p)
    (h:max_value_of_subset (·≤·) P id value) : max_value_of_subset (·≤·) Q id value := by
  rcases h with ⟨best,⟨hb,hu⟩,he⟩
  obtain ⟨q,hq,hbq⟩:=hpq best hb
  obtain ⟨p,hp,hqp'⟩:=hqp q hq
  have hpb:=hu p hp
  dsimp only [id] at he hpb
  have heq:q=best:=by omega
  subst q
  refine ⟨best,⟨hq,?_⟩,he⟩
  intro q hq
  obtain ⟨p,hp,hqp'⟩:=hqp q hq
  exact le_trans hqp' (hu p hp)
end
end CF09P080
