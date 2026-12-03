import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_endpoint
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P063_1569D_inconvenient_pairs_bijection
namespace CF09P063
open AUXLib SumLib MaxMinLib
noncomputable section
noncomputable local instance enumerationDecidable (P:Prop) : Decidable P := Classical.propDecidable P

def IndexOf (indices:List Int) (q:Int) : Int :=
  if h:∃i,(0≤i ∧ i<Zlength indices) ∧ Znth i indices 0=q then Classical.choose h else 0

theorem index_of_spec {indices:List Int} {q:Int} (hq:q∈indices) :
    (0≤IndexOf indices q ∧ IndexOf indices q<Zlength indices) ∧ Znth (IndexOf indices q) indices 0=q := by
  have he:=member_index indices 0 q hq
  unfold IndexOf
  rw [dif_pos he]
  exact Classical.choose_spec he

theorem mono_nth_injective {l:List Int} {i j:Int} (hm:mono_inc l)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) (he:Znth i l 0=Znth j l 0) : i=j := by
  rcases lt_trichotomy i j with h | h | h
  · have hh:=hm i j hi.1 h hj.2; omega
  · exact h
  · have hh:=hm j i hj.1 h hi.2; omega

theorem enumeration_endpoint_card {Entry:Int×Int → Int → Int → Prop} {people:List (Int×Int)}
    {p g k:Int} {groups keys:List Int} {Inc:Int → Prop}
    (hen:EnumeratesEntries Entry people p groups keys)
    (hf:∀person g1 k1 g2 k2,Entry person g1 k1 → Entry person g2 k2 → g1=g2 ∧ k1=k2)
    (hgeom:∀q,0≤q ∧ q<p → (Inc q ↔ ∃kq,Entry (Znth q people (0,0)) g kq ∧ kq≠k)) :
    SumLib.sum (fun q:Int => 0≤q ∧ q<p) (fun q => if Inc q then 1 else 0)=
      SumLib.sum (fun t:Int => 0≤t ∧ t<Zlength groups)
        (fun t => if Znth t groups 0=g ∧ Znth t keys 0≠k then 1 else 0) := by
  obtain ⟨indices,hilen,hgk,hm,hindexed,hcomplete⟩:=hen
  rw [←range_filter_indicator 0 p Inc _,
    ←range_filter_indicator 0 (Zlength groups) (fun t => Znth t groups 0=g ∧ Znth t keys 0≠k) _]
  apply finite_card_bijection _ _ (IndexOf indices) (fun t => Znth t indices 0)
  · rintro q ⟨hq,hinc⟩
    obtain ⟨kq,hentry,hne⟩:=(hgeom q hq).mp hinc
    have hin:=hcomplete q hq ⟨g,kq,hentry⟩
    obtain ⟨ht,hval⟩:=index_of_spec hin
    have he:=(hindexed (IndexOf indices q) ht).2
    rw [hval] at he
    have hfun:=hf _ _ _ _ _ he hentry
    exact ⟨by omega,hfun.1,by omega⟩
  · rintro t ⟨ht,hgroup,hne⟩
    have hti:0≤t ∧ t<Zlength indices:=by omega
    obtain ⟨hq,hentry⟩:=hindexed t hti
    refine ⟨hq,(hgeom _ hq).mpr ⟨Znth t keys 0,?_,hne⟩⟩
    rwa [hgroup] at hentry
  · rintro q ⟨hq,hinc⟩
    obtain ⟨kq,hentry,hne⟩:=(hgeom q hq).mp hinc
    exact (index_of_spec (hcomplete q hq ⟨g,kq,hentry⟩)).2
  · rintro t ⟨ht,_⟩
    have hti:0≤t ∧ t<Zlength indices:=by omega
    have hin:Znth t indices 0∈indices:=Znth_In_Zlength _ _ _ hti
    obtain ⟨hi,he⟩:=index_of_spec hin
    exact mono_nth_injective hm hi hti he

theorem pre_on_street {xs ys:List Int} {people:List (Int×Int)} (hp:Pre xs ys people) {i:Int}
    (hi:0≤i ∧ i<Zlength people) : OnStreet xs ys (Znth i people (0,0)) :=
  (Forall_Znth _ (0,0) people).mp hp.1 i hi

theorem vertical_endpoint_card {xs ys:List Int} {people:List (Int×Int)} {p g k:Int} {groups keys:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (he:VerticalEntry xs ys (Znth p people (0,0)) g k)
    (hen:EnumeratesEntries (VerticalEntry xs ys) people p groups keys) :
    SumLib.sum (fun q:Int => 0≤q ∧ q<p)
      (fun q => if Inconvenient xs ys (Znth q people (0,0)) (Znth p people (0,0)) then 1 else 0)=
      SumLib.sum (fun t:Int => 0≤t ∧ t<Zlength groups)
        (fun t => if Znth t groups 0=g ∧ Znth t keys 0≠k then 1 else 0) := by
  apply enumeration_endpoint_card hen
    (fun _ _ _ _ _ h1 h2 => vertical_functional hpre.2.2.1 h1 h2)
  intro q hq
  exact inconvenient_vertical_iff hpre.2.2.1 (pre_on_street hpre ⟨hq.1,by omega⟩) (pre_on_street hpre hp) he

theorem horizontal_endpoint_card {xs ys:List Int} {people:List (Int×Int)} {p g k:Int} {groups keys:List Int}
    (hpre:Pre xs ys people) (hp:0≤p ∧ p<Zlength people)
    (he:HorizontalEntry xs ys (Znth p people (0,0)) g k)
    (hen:EnumeratesEntries (HorizontalEntry xs ys) people p groups keys) :
    SumLib.sum (fun q:Int => 0≤q ∧ q<p)
      (fun q => if Inconvenient xs ys (Znth q people (0,0)) (Znth p people (0,0)) then 1 else 0)=
      SumLib.sum (fun t:Int => 0≤t ∧ t<Zlength groups)
        (fun t => if Znth t groups 0=g ∧ Znth t keys 0≠k then 1 else 0) := by
  apply enumeration_endpoint_card hen
    (fun _ _ _ _ _ h1 h2 => horizontal_functional hpre.2.1 h1 h2)
  intro q hq
  exact inconvenient_horizontal_iff hpre.2.1 (pre_on_street hpre ⟨hq.1,by omega⟩) he
end
end CF09P063
