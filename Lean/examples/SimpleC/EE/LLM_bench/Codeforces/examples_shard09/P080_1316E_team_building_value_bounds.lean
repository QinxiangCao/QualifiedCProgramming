import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_correct
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_storage
namespace CF09P080
open AUXLib
noncomputable section

theorem live_zero_bounds {aud original sorted order:List Int} {skill:List (List Int)} {n p k i source:Int}
    (d:List Int) (values:List Int) (hn:0<n) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d))
    (pre:Pre k aud skill) (hlen:Zlength order=n) (hi:0≤i ∧ i≤n)
    (hstate:SortedPeopleState aud original sorted order)
    (hb:∀q:Int,0≤q ∧ q<n → 1≤Znth q sorted 0 ∧ Znth q sorted 0≤1000000000)
    (ho:∀q:Int,0≤q ∧ q<n → 0≤Znth q order 0 ∧ Znth q order 0<n)
    (hflat:∀idx:Int,0≤idx ∧ idx<n*p → 1≤Znth idx skill.flatten 0 ∧ Znth idx skill.flatten 0≤1000000000)
    (hs:0≤source ∧ source<Z.pow 2 p) (hv:Z.pow 2 p≤Zlength values)
    (table:BoundedTeamDPTable aud skill order p k i values)
    (hf:Znth source values 0≠TeamNegInf) :
    0≤Znth source values 0 ∧ Znth source values 0≤i*1000000000 := by
  have he:Znth source values TeamNegInf=Znth source values 0:=Znth_indep _ _ _ _ (by omega)
  have h:=dp_live_value_bounds d values hn ha hp pre hlen hi hstate hb ho hflat hs table (by rw [he]; exact hf)
  simpa only [he] using h

theorem flat_role_score {aud order:List Int} {skill:List (List Int)} {n p k i role person:Int}
    (d:List Int) (hn:0<n) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d)) (pre:Pre k aud skill)
    (hlen:Zlength order=n) (hperson:person=Znth (n-1-i) order 0)
    (hb:0≤person ∧ person<n) (hr:0≤role ∧ role<p) :
    Znth (person*p+role) skill.flatten 0=Znth role (Znth (Znth (Zlength order-1-i) order 0) skill []) 0 := by
  have dims:=pre_dimensions d hn ha hp pre
  rw [←nested_flat skill p person role (by omega) hr dims.2.2,hlen,←hperson]

theorem score_limit {i n base added:Int} (hn:n≤100000) (hi:i<n)
    (hb:0≤base ∧ base≤i*1000000000) (ha:0≤added ∧ added≤1000000000) :
    TeamNegInf<base+added ∧ base+added≤100000000000000 := by
  have hneg:=neg_inf_negative
  constructor <;> omega
end
end CF09P080
