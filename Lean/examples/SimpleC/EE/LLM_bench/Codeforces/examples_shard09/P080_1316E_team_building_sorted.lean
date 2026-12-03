import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_heap_frame
namespace CF09P080
open AUXLib
noncomputable section

theorem permutation_lookup {a o a' o':List Int} {n q:Int}
    (ha:Zlength a=n) (ho:Zlength o=n) (ha':Zlength a'=n) (ho':Zlength o'=n)
    (hid:∀i:Int,0≤i ∧ i<n → Znth i o 0=i) (hp:PeoplePermutation a o a' o') (hq:0≤q ∧ q<n) :
    (0≤Znth q o' 0 ∧ Znth q o' 0<n) ∧ Znth q a' 0=Znth (Znth q o' 0) a 0 := by
  have hz:=zip_length (g:=a') (k:=o') (by omega)
  have hm:=nth_member (a'.zip o') (0,0) (i:=q) (by omega)
  rw [zip_nth (by omega) (by omega)] at hm
  have hm':(Znth q a' 0,Znth q o' 0)∈a.zip o:=hp.mem_iff.mpr hm
  obtain ⟨i,hi,he⟩:=member_index (a.zip o) (0,0) hm'
  have hz0:=zip_length (g:=a) (k:=o) (by omega)
  rw [zip_nth (by omega) (by omega)] at he
  have h1:=congrArg Prod.fst he
  have h2:=congrArg Prod.snd he
  dsimp only at h1 h2
  rw [hid i (by omega)] at h2
  rw [←h2]
  exact ⟨⟨hi.1,by omega⟩,h1.symm⟩

theorem sorted_state_intro {a o a' o':List Int} {n:Int}
    (ha:Zlength a=n) (ho:Zlength o=n) (ha':Zlength a'=n) (ho':Zlength o'=n)
    (hid:∀i:Int,0≤i ∧ i<n → Znth i o 0=i) (hp:PeoplePermutation a o a' o')
    (hs:ListLib.increasing a') : SortedPeopleState a o a' o' := by
  refine ⟨by omega,by omega,hp,hs,?_⟩
  intro q hq
  rw [ha]
  exact permutation_lookup ha ho ha' ho' hid hp (by omega)

theorem sorted_audience_bounds {a o a' o':List Int} {n:Int}
    (ha:Zlength a=n) (ho:Zlength o=n) (ha':Zlength a'=n) (ho':Zlength o'=n)
    (hid:∀i:Int,0≤i ∧ i<n → Znth i o 0=i) (hp:PeoplePermutation a o a' o')
    (hb:∀i:Int,0≤i ∧ i<n → 1≤Znth i a 0 ∧ Znth i a 0≤1000000000) :
    ∀q:Int,0≤q ∧ q<n → 1≤Znth q a' 0 ∧ Znth q a' 0≤1000000000 := by
  intro q hq
  have h:=permutation_lookup ha ho ha' ho' hid hp hq
  rw [h.2]
  exact hb _ h.1

theorem concat_length (rows:List (List Int)) (width:Int) (h:Forall (fun row => Zlength row=width) rows) :
    Zlength rows.flatten=Zlength rows*width := by
  induction h with
  | nil => change (0:Int)=0*width; omega
  | cons hr hs ih =>
    simp only [List.flatten_cons,Zlength_app,Zlength_cons,hr,ih]
    ring

theorem skill_length {aud:List Int} {skill:List (List Int)} {k n p:Int} (d:List Int)
    (hn:2≤n) (pre:Pre k aud skill) (ha:n=Zlength aud) (hp:p=Zlength (Znth 0 skill d)) :
    Zlength skill.flatten=n*p := by
  rcases pre with ⟨hlen,w,hw,hlen',hrows⟩
  have h0:Zlength (Znth 0 skill d)=w:=(Forall_Znth _ d skill).mp hrows 0 ⟨by omega,by omega⟩
  rw [concat_length skill w hrows]
  congr 1 <;> omega
end
end CF09P080
