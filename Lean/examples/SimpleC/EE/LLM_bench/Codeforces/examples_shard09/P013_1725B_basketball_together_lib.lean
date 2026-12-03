import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.LocallyFinite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib
open AUXLib
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P
namespace Geo
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib (prefix_snoc nth_mem mem_index)
end Geo
noncomputable def TeamMembers (p:List Int) (team:Int→Int) (t:Int) : Finset Int :=
  (Finset.Ico 0 (Zlength p)).filter (fun i=>team i=t)
noncomputable def CanWinTeams (p:List Int) (D wins:Int) : Prop := ∃team:Int→Int,
  (∀i,0≤i ∧ i<Zlength p→0≤team i ∧ team i≤wins) ∧
  (∀t,1≤t ∧ t≤wins→∃mx leader,(0≤leader ∧ leader<Zlength p) ∧ team leader=t ∧ mx=Znth leader p 0 ∧
    (∀i,0≤i ∧ i<Zlength p→team i=t→Znth i p 0≤mx) ∧ (TeamMembers p team t).card*mx>D)
def Pre (_D:Int) (_p:List Int) : Prop := True
noncomputable def Spec (D:Int) (p:List Int) (out:Int) : Prop := CanWinTeams p D out ∧ ∀wins,CanWinTeams p D wins→wins≤out
def TeamNeed (D power:Int) : Int := D/power+1
def NeedPrefix (sorted:List Int) (D done:Int) : Int := ((sublist 0 done sorted).map (TeamNeed D)).foldr (·+·) 0
def BasketballGreedyPrefix (sorted:List Int) (D done used:Int) : Prop := used=NeedPrefix sorted D done

theorem prefix_zero (p:List Int) (D:Int) : BasketballGreedyPrefix p D 0 0 := rfl

theorem prefix_step (p:List Int) (D k:Int) (hk:0≤k ∧ k<Zlength p) :
    NeedPrefix p D (k+1)=NeedPrefix p D k+TeamNeed D (Znth k p 0) := by
  unfold NeedPrefix
  rw[Geo.prefix_snoc p k hk,List.map_append,List.foldr_append]
  have hfold:∀xs:List Int,∀z:Int,xs.foldr (·+·) z=xs.foldr (·+·) 0+z := by
    intro xs
    induction xs with
    | nil => intro z;change z=0+z;omega
    | cons x xs ih => intro z;change x+xs.foldr (·+·) z=(x+xs.foldr (·+·) 0)+z;rw[ih];ring
  rw[hfold]
  simp only[List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,Int.add_zero]

theorem need_positive (D p:Int) (hd:0≤D) (hp:0<p) : 1≤TeamNeed D p := by
  have hh:=Int.ediv_nonneg hd (by omega : 0≤p)
  unfold TeamNeed;omega

theorem need_wins (D p:Int) (hp:0<p) : D<TeamNeed D p*p := by
  have hh:=Int.emod_lt_of_pos D hp
  have he:=Int.ediv_add_emod D p
  unfold TeamNeed
  nlinarith

theorem need_le_size (D p size:Int) (hp:0<p) (hw:D<size*p) : TeamNeed D p≤size := by
  have hr:=Int.emod_nonneg D (by omega : p≠0)
  have he:=Int.ediv_add_emod D p
  unfold TeamNeed
  by_contra h
  have hh:0≤(D/p-size)*p := mul_nonneg (by omega) (by omega)
  nlinarith

theorem need_antitone (D p q:Int) (hd:0≤D) (hp:0<p) (hpq:p≤q) : TeamNeed D q≤TeamNeed D p := by
  apply need_le_size D q _ (by omega)
  have hh:=need_wins D p hp
  have hn:=need_positive D p hd hp
  nlinarith [mul_nonneg (show 0≤TeamNeed D p by omega) (show 0≤q-p by omega)]

theorem permutation_bounds (p q:List Int) (lo hi:Int) (hp:p.Perm q)
    (hb:∀i,0≤i ∧ i<Zlength p→lo≤Znth i p 0 ∧ Znth i p 0≤hi) :
    ∀j,0≤j ∧ j<Zlength q→lo≤Znth j q 0 ∧ Znth j q 0≤hi := by
  intro j hj
  have hmem:Znth j q 0∈p := hp.mem_iff.mpr (Geo.nth_mem q j hj)
  rcases Geo.mem_index p _ hmem with ⟨i,hi',he⟩
  rw[←he]
  exact hb i hi'

def IndexIso (p q:List Int) : Prop := ∃f g:Int→Int,
  Zlength p=Zlength q ∧
  (∀i,0≤i ∧ i<Zlength p→(0≤f i ∧ f i<Zlength q) ∧ g (f i)=i ∧ Znth (f i) q 0=Znth i p 0) ∧
  (∀j,0≤j ∧ j<Zlength q→(0≤g j ∧ g j<Zlength p) ∧ f (g j)=j ∧ Znth (g j) p 0=Znth j q 0)

theorem iso_cons (p q:List Int) (a:Int) (h:IndexIso p q) : IndexIso (a::p) (a::q) := by
  rcases h with ⟨f,g,hlen,hf,hg⟩
  let f':=fun i:Int=>if i=0 then 0 else f (i-1)+1
  let g':=fun i:Int=>if i=0 then 0 else g (i-1)+1
  refine ⟨f',g',by rw[Zlength_cons,Zlength_cons,hlen],?_,?_⟩
  · intro i hi
    by_cases he:i=0
    · subst i
      change (0≤0 ∧ 0<Zlength (a::q)) ∧ 0=0 ∧ Znth 0 (a::q) 0=Znth 0 (a::p) 0
      rw[Znth0_cons,Znth0_cons]
      exact ⟨⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg q;omega⟩,rfl,rfl⟩
    · rw[Zlength_cons] at hi
      obtain ⟨hb,hinv,hread⟩:=hf (i-1) (by omega)
      have hne:f (i-1)+1≠0 := by omega
      dsimp only[f',g']
      rw[if_neg he,if_neg hne,Int.add_sub_cancel]
      refine ⟨⟨by omega,by rw[Zlength_cons];omega⟩,by rw[hinv];omega,?_⟩
      rw[Znth_cons 0 (f (i-1)+1) a q (by omega),Znth_cons 0 i a p (by omega),Int.add_sub_cancel]
      exact hread
  · intro j hj
    by_cases he:j=0
    · subst j
      change (0≤0 ∧ 0<Zlength (a::p)) ∧ 0=0 ∧ Znth 0 (a::p) 0=Znth 0 (a::q) 0
      rw[Znth0_cons,Znth0_cons]
      exact ⟨⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg p;omega⟩,rfl,rfl⟩
    · rw[Zlength_cons] at hj
      obtain ⟨hb,hinv,hread⟩:=hg (j-1) (by omega)
      have hne:g (j-1)+1≠0 := by omega
      dsimp only[f',g']
      rw[if_neg he,if_neg hne,Int.add_sub_cancel]
      refine ⟨⟨by omega,by rw[Zlength_cons];omega⟩,by rw[hinv];omega,?_⟩
      rw[Znth_cons 0 (g (j-1)+1) a p (by omega),Znth_cons 0 j a q (by omega),Int.add_sub_cancel]
      exact hread

theorem iso_swap (a b:Int) (p:List Int) : IndexIso (a::b::p) (b::a::p) := by
  let f:=fun i:Int=>if i=0 then 1 else if i=1 then 0 else i
  have hgeneral:∀a b:Int,∀i:Int,0≤i ∧ i<Zlength (a::b::p)→
      (0≤f i ∧ f i<Zlength (b::a::p)) ∧ f (f i)=i ∧ Znth (f i) (b::a::p) 0=Znth i (a::b::p) 0 := by
    intro x y i hi
    rcases (show i=0 ∨ i=1 ∨ 2≤i by omega) with he|he|hb
    · subst i
      change (0≤1 ∧ 1<Zlength (y::x::p)) ∧ 0=0 ∧ x=x
      exact ⟨⟨by omega,by rw[Zlength_cons,Zlength_cons];have :=Zlength_nonneg p;omega⟩,rfl,rfl⟩
    · subst i
      change (0≤0 ∧ 0<Zlength (y::x::p)) ∧ 1=1 ∧ y=y
      exact ⟨⟨by omega,by rw[Zlength_cons,Zlength_cons];have :=Zlength_nonneg p;omega⟩,rfl,rfl⟩
    · have he:f i=i := by dsimp only[f];rw[if_neg (by omega),if_neg (by omega)]
      rw[he,he]
      refine ⟨⟨hi.1,by rw[Zlength_cons,Zlength_cons] at hi ⊢;omega⟩,rfl,?_⟩
      rw[Znth_cons 0 i y (x::p) (by omega),Znth_cons 0 i x (y::p) (by omega),Znth_cons 0 (i-1) x p (by omega),Znth_cons 0 (i-1) y p (by omega)]
  exact ⟨f,f,by rw[Zlength_cons,Zlength_cons,Zlength_cons,Zlength_cons],hgeneral a b,hgeneral b a⟩

theorem iso_trans (p q r:List Int) (hp:IndexIso p q) (hq:IndexIso q r) : IndexIso p r := by
  rcases hp with ⟨f,g,hpq,hf,hg⟩
  rcases hq with ⟨f',g',hqr,hf',hg'⟩
  refine ⟨fun i=>f' (f i),fun j=>g (g' j),hpq.trans hqr,?_,?_⟩
  · intro i hi
    have h1:=hf i hi;have h2:=hf' (f i) h1.1
    exact ⟨h2.1,by dsimp only;rw[h2.2.1,h1.2.1],h2.2.2.trans h1.2.2⟩
  · intro j hj
    have h1:=hg' j hj;have h2:=hg (g' j) h1.1
    exact ⟨h2.1,by dsimp only;rw[h2.2.1,h1.2.1],h2.2.2.trans h1.2.2⟩

theorem permutation_iso (p q:List Int) (hp:p.Perm q) : IndexIso p q := by
  induction hp with
  | nil => exact ⟨id,id,rfl,(fun i hi=>⟨hi,rfl,rfl⟩),(fun j hj=>⟨hj,rfl,rfl⟩)⟩
  | cons a hp ih => exact iso_cons _ _ a ih
  | swap a b p => exact iso_swap _ _ p
  | trans hp hq ihp ihq => exact iso_trans _ _ _ ihp ihq

theorem members_mem (p:List Int) (team:Int→Int) (t i:Int) : i∈TeamMembers p team t ↔ (0≤i ∧ i<Zlength p) ∧ team i=t := by
  simp only[TeamMembers,Finset.mem_filter,Finset.mem_Ico]

theorem teams_permutation (p q:List Int) (D k:Int) (hp:p.Perm q) (hw:CanWinTeams p D k) : CanWinTeams q D k := by
  rcases permutation_iso p q hp with ⟨f,g,hlen,hf,hg⟩
  rcases hw with ⟨team,hbounds,hteams⟩
  refine ⟨fun j=>team (g j),(fun j hj=>hbounds (g j) (hg j hj).1),?_⟩
  intro t ht
  rcases hteams t ht with ⟨mx,lead,hlead,htlead,hmax,hpower,hwin⟩
  have hcard:(TeamMembers p team t).card=(TeamMembers q (fun j=>team (g j)) t).card := by
    apply Finset.card_nbij' f g
    · intro i hi
      have hh:=(members_mem p team t i).mp hi
      have hfi:=hf i hh.1
      apply (members_mem q _ t (f i)).mpr
      exact ⟨hfi.1,by rw[hfi.2.1];exact hh.2⟩
    · intro j hj
      have hh:=(members_mem q _ t j).mp hj
      exact (members_mem p team t (g j)).mpr ⟨(hg j hh.1).1,hh.2⟩
    · intro i hi
      exact (hf i ((members_mem p team t i).mp hi).1).2.1
    · intro j hj
      exact (hg j ((members_mem q _ t j).mp hj).1).2.1
  have hl:=hf lead hlead
  refine ⟨mx,f lead,hl.1,by dsimp only;rw[hl.2.1];exact htlead,hmax.trans hl.2.2.symm,?_,?_⟩
  · intro j hj htj
    rw[←(hg j hj).2.2]
    exact hpower (g j) (hg j hj).1 htj
  · rw[←hcard];exact hwin

theorem win_nonneg (p:List Int) (D k:Int) (hn:0<Zlength p) (hw:CanWinTeams p D k) : 0≤k := by
  obtain ⟨team,hb,_⟩:=hw
  have hh:=hb 0 ⟨by omega,hn⟩
  omega

theorem members_total_bound (p:List Int) (team:Int→Int) (ts:Finset Int) :
    (∑t∈ts,((TeamMembers p team t).card:Int))≤Zlength p := by
  have hdis:(ts:Set Int).PairwiseDisjoint (TeamMembers p team) := by
    intro a ha b hb hne
    apply Finset.disjoint_left.mpr
    intro i hi hj
    have h1:=((members_mem p team a i).mp hi).2
    have h2:=((members_mem p team b i).mp hj).2
    exact hne (h1.symm.trans h2)
  have hsub:ts.biUnion (TeamMembers p team)⊆Finset.Ico 0 (Zlength p) := by
    intro i hi
    rcases Finset.mem_biUnion.mp hi with ⟨t,ht,hi⟩
    exact Finset.mem_Ico.mpr ((members_mem p team t i).mp hi).1
  have hc:=Finset.card_le_card hsub
  rw[Finset.card_biUnion hdis,Int.card_Ico] at hc
  have hcast:((∑t∈ts,(TeamMembers p team t).card:Nat):Int)≤((Zlength p-0).toNat:Int) := Int.ofNat_le.mpr hc
  rw[Nat.cast_sum] at hcast
  have hn:=Zlength_nonneg p
  omega

theorem prefix_finset (p:List Int) (D k:Int) (hk:0≤k ∧ k≤Zlength p) :
    NeedPrefix p D k=∑j∈Finset.Ico 0 k,TeamNeed D (Znth j p 0) := by
  have hnat:∀m:Nat,(m:Int)≤Zlength p→NeedPrefix p D m=∑j∈Finset.Ico 0 (m:Int),TeamNeed D (Znth j p 0) := by
    intro m
    induction m with
    | zero => intro hm;change NeedPrefix p D 0=∑j∈Finset.Ico (0:Int) 0,TeamNeed D (Znth j p 0);rw[Finset.Ico_self,Finset.sum_empty];rfl
    | succ m ih =>
      intro hm
      have hm':(m:Int)<Zlength p := by omega
      change NeedPrefix p D ((m:Int)+1)=∑j∈Finset.Ico 0 ((m:Int)+1),TeamNeed D (Znth j p 0)
      rw[prefix_step p D m ⟨by omega,hm'⟩,ih (by omega)]
      have hs:Finset.Ico (0:Int) ((m:Int)+1)=insert (m:Int) (Finset.Ico 0 (m:Int)) := by
        ext i;simp only[Finset.mem_Ico,Finset.mem_insert];omega
      rw[hs,Finset.sum_insert (by simp only[Finset.mem_Ico];omega)]
      ring
  have hh:=hnat k.toNat (by omega)
  simpa only[Int.toNat_of_nonneg hk.1] using hh

theorem interval_sum_lower (s:Finset Int) (g:Int→Int) (base n:Int)
    (hb:∀i,i∈s→base≤i ∧ i<n) (hmono:∀a b,base≤a→a≤b→b<n→g a≤g b) :
    ∑i∈Finset.Ico base (base+s.card),g i ≤ ∑i∈s,g i := by
  induction s using Finset.induction_on_min generalizing base with
  | h0 => simp only[Finset.card_empty,Int.natCast_zero,Int.add_zero,Finset.Ico_self,Finset.sum_empty,le_refl]
  | @step a s hmin ih =>
    have hnot:a∉s := fun ha=>lt_irrefl a (hmin a ha)
    have ha:=hb a (Finset.mem_insert_self a s)
    have hb':∀i,i∈s→base+1≤i ∧ i<n := by
      intro i hi
      have hh:=hb i (Finset.mem_insert_of_mem hi)
      have hlt:=hmin i hi
      omega
    have hmono':∀x y,base+1≤x→x≤y→y<n→g x≤g y := by
      intro x y hx hxy hyn;exact hmono x y (by omega) hxy hyn
    have hi:=ih (base+1) hb' hmono'
    have hga:=hmono base a (le_refl _) ha.1 ha.2
    rw[Finset.card_insert_of_notMem hnot,Finset.sum_insert hnot]
    have hset:Finset.Ico base (base+(s.card+1:Nat))=insert base (Finset.Ico (base+1) (base+1+s.card)) := by
      ext i
      simp only[Finset.mem_Ico,Finset.mem_insert,Int.natCast_add,Int.natCast_one]
      omega
    rw[hset,Finset.sum_insert (by simp only[Finset.mem_Ico];omega)]
    omega

theorem prefix_monotone (p:List Int) (D a b:Int) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (ha:0≤a) (hab:a≤b) (hb:b≤Zlength p) :
    NeedPrefix p D a≤NeedPrefix p D b := by
  rw[prefix_finset p D a ⟨ha,by omega⟩,prefix_finset p D b ⟨by omega,hb⟩]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro i hi
    have hh:=Finset.mem_Ico.mp hi
    exact Finset.mem_Ico.mpr (by omega)
  · intro i hi _
    have hh:=Finset.mem_Ico.mp hi
    have hn:=need_positive D (Znth i p 0) hd (hp i (by omega))
    omega

theorem winning_leaders (p:List Int) (D k:Int) (team:Int→Int)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0)
    (ht:∀t,1≤t ∧ t≤k→∃mx leader,(0≤leader ∧ leader<Zlength p) ∧ team leader=t ∧ mx=Znth leader p 0 ∧
      (∀i,0≤i ∧ i<Zlength p→team i=t→Znth i p 0≤mx) ∧ (TeamMembers p team t).card*mx>D) :
    ∃lead:Int→Int,∀t,1≤t ∧ t≤k→(0≤lead t ∧ lead t<Zlength p) ∧ team (lead t)=t ∧
      TeamNeed D (Znth (lead t) p 0)≤(TeamMembers p team t).card := by
  classical
  choose mx lead hlead using ht
  let l:=fun t:Int=>if h:1≤t ∧ t≤k then lead t h else 0
  refine ⟨l,?_⟩
  intro t ht
  dsimp only[l]
  rw[dif_pos ht]
  have hh:=hlead t ht
  refine ⟨hh.1,hh.2.1,?_⟩
  apply need_le_size D _ _ (hp _ hh.1)
  rw[hh.2.2.1] at hh
  exact hh.2.2.2.2

theorem greedy_lower (p:List Int) (D k:Int) (hn:0<Zlength p) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (ho:mono_noninc p) (hw:CanWinTeams p D k) :
    k≤Zlength p ∧ NeedPrefix p D k≤Zlength p := by
  have hk:=win_nonneg p D k hn hw
  rcases hw with ⟨team,hb,ht⟩
  obtain ⟨lead,hl⟩:=winning_leaders p D k team hp ht
  let ts:=Finset.Icc 1 k
  let ls:=ts.image lead
  have hinj:Set.InjOn lead (ts:Set Int) := by
    intro a ha b hb he
    have ha':=hl a (Finset.mem_Icc.mp ha)
    have hb':=hl b (Finset.mem_Icc.mp hb)
    rw[←ha'.2.1,←hb'.2.1,he]
  have hcard:ls.card=ts.card := Finset.card_image_iff.mpr hinj
  have hts:(ts.card:Int)=k := by dsimp only[ts];rw[Int.card_Icc];omega
  have hls:(ls.card:Int)=k := by rw[hcard,hts]
  have hbound:∀i,i∈ls→0≤i ∧ i<Zlength p := by
    intro i hi
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp hi
    exact (hl t (Finset.mem_Icc.mp ht)).1
  have hsub:ls⊆Finset.Ico 0 (Zlength p) := fun i hi=>Finset.mem_Ico.mpr (hbound i hi)
  have hcount:=Finset.card_le_card hsub
  rw[Int.card_Ico] at hcount
  have hcount':(ls.card:Int)≤((Zlength p-0).toNat:Int) := Int.ofNat_le.mpr hcount
  have hkn:k≤Zlength p := by omega
  refine ⟨hkn,?_⟩
  have hmono:∀a b,0≤a→a≤b→b<Zlength p→TeamNeed D (Znth a p 0)≤TeamNeed D (Znth b p 0) := by
    intro a b ha hab hbn
    exact need_antitone D (Znth b p 0) (Znth a p 0) hd (hp b (by omega)) (ho a b ha hab hbn)
  have hlow:=interval_sum_lower ls (fun i=>TeamNeed D (Znth i p 0)) 0 (Zlength p) hbound hmono
  rw[Int.zero_add,hls,←prefix_finset p D k ⟨hk,hkn⟩] at hlow
  have himage:(∑i∈ls,TeamNeed D (Znth i p 0))=∑t∈ts,TeamNeed D (Znth (lead t) p 0) := Finset.sum_image (fun a ha b hb he=>hinj ha hb he)
  have hneeds:(∑t∈ts,TeamNeed D (Znth (lead t) p 0))≤∑t∈ts,((TeamMembers p team t).card:Int) := by
    apply Finset.sum_le_sum
    intro t ht
    exact (hl t (Finset.mem_Icc.mp ht)).2.2
  exact hlow.trans (himage.le.trans (hneeds.trans (members_total_bound p team ts)))

theorem teams_of_sets (p:List Int) (D k:Int) (hk:0≤k) (sets:Int→Finset Int) (lead:Int→Int)
    (hsubset:∀t,1≤t ∧ t≤k→∀i,i∈sets t→0≤i ∧ i<Zlength p)
    (hdis:∀s t,(1≤s ∧ s≤k)→(1≤t ∧ t≤k)→s≠t→Disjoint (sets s) (sets t))
    (hlead:∀t,1≤t ∧ t≤k→lead t∈sets t)
    (hmax:∀t,1≤t ∧ t≤k→∀i,i∈sets t→Znth i p 0≤Znth (lead t) p 0)
    (hwin:∀t,1≤t ∧ t≤k→(sets t).card*Znth (lead t) p 0>D) : CanWinTeams p D k := by
  classical
  let assigned:=fun i:Int=>∃t,(1≤t ∧ t≤k) ∧ i∈sets t
  let team:=fun i:Int=>if h:assigned i then Classical.choose h else 0
  have hlookup:∀i t,(1≤t ∧ t≤k)→i∈sets t→team i=t := by
    intro i t ht hi
    have hex:assigned i := ⟨t,ht,hi⟩
    dsimp only[team]
    rw[dif_pos hex]
    have hc:=Classical.choose_spec hex
    by_contra hne
    exact Finset.disjoint_left.mp (hdis _ t hc.1 ht hne) hc.2 hi
  have hmembers:∀t,(1≤t ∧ t≤k)→TeamMembers p team t=sets t := by
    intro t ht
    ext i
    rw[members_mem]
    constructor
    · rintro ⟨hi,he⟩
      by_cases ha:assigned i
      · have hc:=Classical.choose_spec ha
        have hv:team i=Classical.choose ha := dif_pos ha
        rw[hv] at he
        rw[←he];exact hc.2
      · have hv:team i=0 := dif_neg ha
        omega
    · intro hi
      exact ⟨hsubset t ht i hi,hlookup i t ht hi⟩
  refine ⟨team,?_,?_⟩
  · intro i hi
    by_cases ha:assigned i
    · have hc:=Classical.choose_spec ha
      have he:team i=Classical.choose ha := dif_pos ha
      rw[he];omega
    · have he:team i=0 := dif_neg ha
      rw[he];omega
  · intro t ht
    refine ⟨Znth (lead t) p 0,lead t,hsubset t ht _ (hlead t ht),hlookup _ t ht (hlead t ht),rfl,?_,?_⟩
    · intro i hi he
      have hm:(i∈TeamMembers p team t) := (members_mem p team t i).mpr ⟨hi,he⟩
      rw[hmembers t ht] at hm
      exact hmax t ht i hm
    · rw[hmembers t ht];exact hwin t ht

theorem prefix_gap (p:List Int) (D a b:Int) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (ha:0≤a) (hab:a≤b) (hb:b≤Zlength p) :
    b-a≤NeedPrefix p D b-NeedPrefix p D a := by
  have haux:∀m:Nat,a+m≤Zlength p→(m:Int)≤NeedPrefix p D (a+m)-NeedPrefix p D a := by
    intro m
    induction m with
    | zero => intro hm;simp only[Int.natCast_zero,Int.add_zero,Int.sub_self,le_refl]
    | succ m ih =>
      intro hm
      have hm':0≤a+(m:Int) ∧ a+(m:Int)<Zlength p := by omega
      have hi:=ih (by omega)
      have hn:=need_positive D (Znth (a+m) p 0) hd (hp _ hm')
      rw[show a+(m+1:Nat)=a+(m:Int)+1 by omega,prefix_step p D (a+m) hm']
      omega
  have hh:=haux (b-a).toNat (by omega)
  have he:((b-a).toNat:Int)=b-a := Int.toNat_of_nonneg (by omega)
  rw[he,show a+(b-a)=b by omega] at hh
  exact hh

def FillFront (p:List Int) (D done t:Int) : Int := done+NeedPrefix p D t-t
noncomputable def GreedyTeam (p:List Int) (D done t:Int) : Finset Int :=
  insert (t-1) (Finset.Ico (FillFront p D done (t-1)) (FillFront p D done t))

theorem front_mono (p:List Int) (D done a b:Int) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (ha:0≤a) (hab:a≤b) (hb:b≤Zlength p) :
    FillFront p D done a≤FillFront p D done b := by
  have hh:=prefix_gap p D a b hd hp ha hab hb
  unfold FillFront;omega

theorem front_bounds (p:List Int) (D done t:Int) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (hcount:0≤done ∧ done≤Zlength p)
    (hbudget:NeedPrefix p D done≤Zlength p) (ht:0≤t ∧ t≤done) :
    done≤FillFront p D done t ∧ FillFront p D done t≤Zlength p := by
  have hlow:=front_mono p D done 0 t hd hp (by omega) ht.1 (by omega)
  have hhi:=front_mono p D done t done hd hp ht.1 ht.2 hcount.2
  have hzero:FillFront p D done 0=done := by unfold FillFront;change done+0-0=done;omega
  have hend:FillFront p D done done=NeedPrefix p D done := by unfold FillFront;omega
  rw[hzero] at hlow
  rw[hend] at hhi
  omega

theorem greedy_team_card (p:List Int) (D done t:Int) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (hcount:0≤done ∧ done≤Zlength p)
    (hbudget:NeedPrefix p D done≤Zlength p) (ht:1≤t ∧ t≤done) :
    ((GreedyTeam p D done t).card:Int)=TeamNeed D (Znth (t-1) p 0) := by
  have hprev:=front_bounds p D done (t-1) hd hp hcount hbudget (by omega)
  have hnext:=front_bounds p D done t hd hp hcount hbudget (by omega)
  have hmono:=front_mono p D done (t-1) t hd hp (by omega) (by omega) (by omega)
  have hstep:=prefix_step p D (t-1) (by omega)
  rw[Int.sub_add_cancel] at hstep
  unfold GreedyTeam
  rw[Finset.card_insert_of_notMem (by simp only[Finset.mem_Ico];omega),Int.card_Ico]
  unfold FillFront at hmono ⊢
  omega

theorem greedy_feasible (p:List Int) (D done:Int) (hd:0≤D)
    (hp:∀i,0≤i ∧ i<Zlength p→0<Znth i p 0) (ho:mono_noninc p)
    (hcount:0≤done ∧ done≤Zlength p) (hbudget:NeedPrefix p D done≤Zlength p) : CanWinTeams p D done := by
  have hb:∀t,1≤t ∧ t≤done→∀i,i∈GreedyTeam p D done t→0≤i ∧ i<Zlength p := by
    intro t ht i hi
    have hprev:=front_bounds p D done (t-1) hd hp hcount hbudget (by omega)
    have hnext:=front_bounds p D done t hd hp hcount hbudget (by omega)
    simp only[GreedyTeam,Finset.mem_insert,Finset.mem_Ico] at hi
    omega
  apply teams_of_sets p D done hcount.1 (GreedyTeam p D done) (fun t=>t-1) hb
  · intro s t hs ht hne
    apply Finset.disjoint_left.mpr
    intro i his hit
    have hsp:=front_bounds p D done (s-1) hd hp hcount hbudget (by omega)
    have htp:=front_bounds p D done (t-1) hd hp hcount hbudget (by omega)
    simp only[GreedyTeam,Finset.mem_insert,Finset.mem_Ico] at his hit
    rcases lt_or_gt_of_ne hne with hst|hst
    · have hm:=front_mono p D done s (t-1) hd hp (by omega) (by omega) (by omega)
      omega
    · have hm:=front_mono p D done t (s-1) hd hp (by omega) (by omega) (by omega)
      omega
  · intro t ht;exact Finset.mem_insert_self _ _
  · intro t ht i hi
    have hi':=hb t ht i hi
    have hp':=front_bounds p D done (t-1) hd hp hcount hbudget (by omega)
    simp only[GreedyTeam,Finset.mem_insert,Finset.mem_Ico] at hi
    exact ho (t-1) i (by omega) (by omega) hi'.2
  · intro t ht
    rw[greedy_team_card p D done t hd hp hcount hbudget ht]
    exact need_wins D (Znth (t-1) p 0) (hp _ (by omega))

theorem cutoff_spec (powers sorted:List Int) (D n done used:Int)
    (hn:1≤n) (hlen:Zlength sorted=n) (hd:1≤D)
    (hp:∀j,0≤j ∧ j<n→1≤Znth j sorted 0) (hperm:powers.Perm sorted) (ho:mono_noninc sorted)
    (hcount:0≤done ∧ done<n) (hprefix:BasketballGreedyPrefix sorted D done used)
    (hused:used≤n) (hcut:used+TeamNeed D (Znth done sorted 0)>n) : Spec D powers done := by
  have hp':∀j,0≤j ∧ j<Zlength sorted→0<Znth j sorted 0 := by intro j hj;have hh:=hp j (by omega);omega
  have hfeas:=greedy_feasible sorted D done (by omega) hp' ho ⟨hcount.1,by omega⟩ (by rw[←hprefix];omega)
  refine ⟨teams_permutation sorted powers D done hperm.symm hfeas,?_⟩
  intro wins hw
  have hs:=teams_permutation powers sorted D wins hperm hw
  have hl:=greedy_lower sorted D wins (by omega) (by omega) hp' ho hs
  by_contra hh
  have hmono:=prefix_monotone sorted D (done+1) wins (by omega) hp' (by omega) (by omega) hl.1
  rw[prefix_step sorted D done (by omega),←hprefix] at hmono
  omega

theorem complete_spec (powers sorted:List Int) (D n used:Int)
    (hn:1≤n) (hlen:Zlength sorted=n) (hd:1≤D)
    (hp:∀j,0≤j ∧ j<n→1≤Znth j sorted 0) (hperm:powers.Perm sorted) (ho:mono_noninc sorted)
    (hprefix:BasketballGreedyPrefix sorted D n used) (hused:used≤n) : Spec D powers n := by
  have hp':∀j,0≤j ∧ j<Zlength sorted→0<Znth j sorted 0 := by intro j hj;have hh:=hp j (by omega);omega
  have hfeas:=greedy_feasible sorted D n (by omega) hp' ho ⟨by omega,by omega⟩ (by rw[←hprefix];omega)
  refine ⟨teams_permutation sorted powers D n hperm.symm hfeas,?_⟩
  intro wins hw
  have hs:=teams_permutation powers sorted D wins hperm hw
  have hl:=greedy_lower sorted D wins (by omega) (by omega) hp' ho hs
  omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib
