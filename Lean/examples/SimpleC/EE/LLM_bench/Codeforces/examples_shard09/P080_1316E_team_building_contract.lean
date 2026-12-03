import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_row_close
namespace CF09P080
open AUXLib SumLib MaxMinLib
noncomputable section

theorem pre_dimensions {aud:List Int} {skill:List (List Int)} {k n p:Int} (d:List Int)
    (hn:0<n) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d)) (pre:Pre k aud skill) :
    Zlength skill=n ∧ p+k≤n ∧ Forall (fun row => Zlength row=p) skill := by
  rcases pre with ⟨hlen,w,hw,hlen',hrows⟩
  have hfirst:Zlength (Znth 0 skill d)=w:=(Forall_Znth _ d skill).mp hrows 0 ⟨by omega,by omega⟩
  have hwp:w=p:=by omega
  exact ⟨by omega,by omega,hwp ▸ hrows⟩

theorem nested_flat (rows:List (List Int)) (width r c:Int) (hr:0≤r ∧ r<Zlength rows)
    (hc:0≤c ∧ c<width) (hw:Forall (fun row => Zlength row=width) rows) :
    Znth c (Znth r rows []) 0=Znth (r*width+c) rows.flatten 0 := by
  induction rows generalizing r with
  | nil => simp only [Zlength_nil] at hr; omega
  | cons row rows ih =>
    cases hw with
    | cons hrow hrows =>
      simp only [List.flatten_cons]
      by_cases hz:r=0
      · subst r
        simp only [Znth0_cons,zero_mul,zero_add]
        exact (ListLib.app_Znth1 0 row rows.flatten c (by change 0≤c ∧ c<Zlength row; omega)).symm
      · rw [Znth_cons [] r row rows (by omega),app_Znth2 0 row rows.flatten (r*width+c) (by
          change Zlength row≤r*width+c
          have hrp:1≤r:=by omega
          nlinarith)]
        rw [show r*width+c-Zlength row=(r-1)*width+c by rw [hrow]; ring]
        exact ih (r-1) (by simp only [Zlength_cons] at hr; omega) hrows

theorem processed_person_bounds {order:List Int} {n i person:Int} (hlen:Zlength order=n)
    (hi:0≤i ∧ i≤n) (ho:∀q:Int,0≤q ∧ q<n → 0≤Znth q order 0 ∧ Znth q order 0<n)
    (h:ProcessedPerson order i person) : 0≤person ∧ person<n := by
  rcases h with ⟨s,hs,he⟩
  rw [he]
  exact ho _ ⟨by omega,by omega⟩

theorem processed_skill_bounds {skill:List (List Int)} {order:List Int} {n p i:Int}
    (hlen:Zlength order=n) (hskill:Zlength skill=n) (hi:0≤i ∧ i≤n)
    (ho:∀q:Int,0≤q ∧ q<n → 0≤Znth q order 0 ∧ Znth q order 0<n)
    (hw:Forall (fun row => Zlength row=p) skill)
    (hflat:∀idx:Int,0≤idx ∧ idx<n*p → 1≤Znth idx skill.flatten 0 ∧ Znth idx skill.flatten 0≤1000000000) :
    ∀role person,0≤role ∧ role<p → ProcessedPerson order i person →
      0≤Znth role (Znth person skill []) 0 ∧ Znth role (Znth person skill []) 0≤1000000000 := by
  intro role person hr hperson
  have hb:=processed_person_bounds hlen hi ho hperson
  rw [nested_flat skill p person role (by omega) hr hw]
  have hf:=hflat (person*p+role) ⟨by nlinarith,by nlinarith⟩
  omega

theorem sorted_processed_bounds {aud original_order sorted order:List Int} {n i:Int}
    (hlen:Zlength order=n) (hstate:SortedPeopleState aud original_order sorted order)
    (hi:0≤i ∧ i≤n)
    (hb:∀q:Int,0≤q ∧ q<n → 1≤Znth q sorted 0 ∧ Znth q sorted 0≤1000000000) :
    ∀person,ProcessedPerson order i person → 0≤Znth person aud 0 ∧ Znth person aud 0≤1000000000 := by
  intro person hperson
  rcases hperson with ⟨s,hs,he⟩
  have hq:0≤Zlength order-1-s ∧ Zlength order-1-s<Zlength order:=by omega
  have hv:=(hstate.2.2.2.2 _ hq).2
  have hbound:=hb (Zlength order-1-s) (by omega)
  rw [he,←hv]
  omega

theorem dp_live_value_bounds {aud original_order sorted order:List Int} {skill:List (List Int)} {n p k i source:Int}
    (d:List Int) (values:List Int) (hn:0<n) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d))
    (pre:Pre k aud skill) (hlen:Zlength order=n) (hi:0≤i ∧ i≤n)
    (hstate:SortedPeopleState aud original_order sorted order)
    (hb:∀q:Int,0≤q ∧ q<n → 1≤Znth q sorted 0 ∧ Znth q sorted 0≤1000000000)
    (ho:∀q:Int,0≤q ∧ q<n → 0≤Znth q order 0 ∧ Znth q order 0<n)
    (hflat:∀idx:Int,0≤idx ∧ idx<n*p → 1≤Znth idx skill.flatten 0 ∧ Znth idx skill.flatten 0≤1000000000)
    (hs:0≤source ∧ source<Z.pow 2 p) (table:BoundedTeamDPTable aud skill order p k i values)
    (hf:Znth source values TeamNegInf≠TeamNegInf) :
    0≤Znth source values TeamNegInf ∧ Znth source values TeamNegInf≤i*1000000000 := by
  have dims:=pre_dimensions d hn ha hp pre
  exact choice_bounds hi.1 (sorted_processed_bounds hlen hstate hi hb)
    (processed_skill_bounds hlen dims.1 hi ho dims.2.2 hflat) (dp_live_choice hs table hf)
end
end CF09P080
