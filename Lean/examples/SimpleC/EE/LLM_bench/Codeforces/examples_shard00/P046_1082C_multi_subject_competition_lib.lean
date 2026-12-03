import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib
open AUXLib
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P
namespace Fishing
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib (range_finset_sum)
end Fishing
namespace Basket
export SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P013_1725B_basketball_together_lib (interval_sum_lower)
end Basket
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (append_read append_last slice_read slice_length slice_snoc)
end Wood

def CandidateSubject (students:List (Int×Int)) (i:Int) : Int := (Znth i students (0,0)).1
def CandidateSkill (students:List (Int×Int)) (i:Int) : Int := (Znth i students (0,0)).2
noncomputable def SubjectSelected (students:List (Int×Int)) (chosen:Int→Prop) (subject:Int) : Finset Int :=
  (Finset.Ico 0 (Zlength students)).filter (fun i=>chosen i ∧ CandidateSubject students i=subject)
noncomputable def Selected (students:List (Int×Int)) (chosen:Int→Prop) : Finset Int :=
  (Finset.Ico 0 (Zlength students)).filter chosen
noncomputable def ValidDelegation (students:List (Int×Int)) (chosen:Int→Prop) : Prop :=
  (∀i,chosen i→ 0≤i ∧ i<Zlength students) ∧
  ∃size:Int,0<size ∧ ∀subject,(∃i,chosen i ∧ CandidateSubject students i=subject)→ ((SubjectSelected students chosen subject).card:Int)=size
noncomputable def DelegationSkill (students:List (Int×Int)) (chosen:Int→Prop) : Int := ∑i∈Selected students chosen,CandidateSkill students i

def Pre (m:Int) (students:List (Int×Int)) : Prop :=
  (1≤Zlength students ∧ Zlength students≤100000) ∧ (1≤m ∧ m≤100000) ∧
  Forall (fun p=>(1≤p.1 ∧ p.1≤m) ∧ (-10000≤p.2 ∧ p.2≤10000)) students
noncomputable def Spec (_m:Int) (students:List (Int×Int)) (out:Int) : Prop :=
  (∃chosen,ValidDelegation students chosen ∧ DelegationSkill students chosen=out) ∧
  ∀chosen,ValidDelegation students chosen→ DelegationSkill students chosen≤out

def CandidatesSorted (students:List (Int×Int)) : Prop := ∀i j,
  (0≤i ∧ i<j ∧ j<Zlength students)→ CandidateSubject students i<CandidateSubject students j ∨
    (CandidateSubject students i=CandidateSubject students j ∧ CandidateSkill students j≤CandidateSkill students i)
def SubjectBoundary (students:List (Int×Int)) (p:Int) : Prop :=
  (0≤p ∧ p≤Zlength students) ∧ (p=0 ∨ p=Zlength students ∨ CandidateSubject students (p-1)≠CandidateSubject students p)
def SubjectBlockStart (students:List (Int×Int)) (p:Int) : Prop :=
  (0≤p ∧ p<Zlength students) ∧ (p=0 ∨ CandidateSubject students (p-1)≠CandidateSubject students p)
def SkillSum (students:List (Int×Int)) (lo hi:Int) : Int := ((sublist lo hi students).map Prod.snd).foldr (·+·) 0
def SubjectHasK (students:List (Int×Int)) (start k:Int) : Prop :=
  SubjectBlockStart students start ∧ 1≤k ∧ start+k≤Zlength students ∧ ∀t,start≤t ∧ t<start+k→ CandidateSubject students t=CandidateSubject students start
noncomputable def SubjectContribution (students:List (Int×Int)) (start k:Int) : Int :=
  if SubjectHasK students start k then max 0 (SkillSum students start (start+k)) else 0
noncomputable def CompletedContribution (students:List (Int×Int)) (processed k:Int) : Int :=
  ∑start∈(Finset.Ico 0 processed).filter (SubjectBlockStart students),SubjectContribution students start k
noncomputable def CompetitionOuterState (students:List (Int×Int)) (processed:Int) (totals:List Int) : Prop :=
  SubjectBoundary students processed ∧ Zlength totals=Zlength students+1 ∧ Znth 0 totals 0=0 ∧
    ∀k,1≤k ∧ k≤Zlength students→ Znth k totals 0=CompletedContribution students processed k
noncomputable def CompetitionInnerState (students:List (Int×Int)) (start done pref:Int) (totals:List Int) : Prop :=
  0≤start ∧ start≤done ∧ done≤Zlength students ∧ SubjectBoundary students start ∧
  (start<done→ ∀t,start≤t ∧ t<done→ CandidateSubject students t=CandidateSubject students start) ∧
  pref=SkillSum students start done ∧ Zlength totals=Zlength students+1 ∧ Znth 0 totals 0=0 ∧
  ∀k,1≤k ∧ k≤Zlength students→ Znth k totals 0=CompletedContribution students start k+
    (if 1≤k ∧ k≤done-start then SubjectContribution students start k else 0)
def CompetitionAnswerPrefix (totals:List Int) (n done answer:Int) : Prop :=
  Zlength totals=n+1 ∧ (0≤done ∧ done≤n) ∧ 0≤answer ∧
  (answer=0 ∨ ∃k,(1≤k ∧ k≤done) ∧ answer=Znth k totals 0) ∧ ∀k,1≤k ∧ k≤done→ Znth k totals 0≤answer

theorem subject_monotone (students:List (Int×Int)) (hs:CandidatesSorted students) (i j:Int)
    (hi:0≤i) (hij:i≤j) (hj:j<Zlength students) : CandidateSubject students i≤CandidateSubject students j := by
  by_cases he:i=j
  · rw[he]
  · rcases hs i j (by omega) with h|h <;> omega

theorem skills_antitone (students:List (Int×Int)) (hs:CandidatesSorted students) (i j:Int)
    (hi:0≤i) (hij:i≤j) (hj:j<Zlength students) (he:CandidateSubject students i=CandidateSubject students j) :
    CandidateSkill students j≤CandidateSkill students i := by
  by_cases hij':i=j
  · rw[hij']
  · rcases hs i j (by omega) with h|h
    · omega
    · exact h.2

theorem subject_between (students:List (Int×Int)) (hs:CandidatesSorted students) (i j t:Int)
    (hi:0≤i) (ht:i≤t ∧ t≤j) (hj:j<Zlength students) (he:CandidateSubject students i=CandidateSubject students j) :
    CandidateSubject students t=CandidateSubject students i := by
  have h1:=subject_monotone students hs i t hi ht.1 (by omega)
  have h2:=subject_monotone students hs t j (by omega) ht.2 hj
  omega

theorem start_before_different (students:List (Int×Int)) (hs:CandidatesSorted students) (start i:Int)
    (hb:SubjectBlockStart students start) (hi:0≤i ∧ i<start) : CandidateSubject students i<CandidateSubject students start := by
  have h1:=subject_monotone students hs i (start-1) hi.1 (by omega) (by have :=hb.1;omega)
  have h2:=subject_monotone students hs (start-1) start (by omega) (by omega) hb.1.2
  rcases hb.2 with hz|hne
  · omega
  · omega

theorem starts_unique (students:List (Int×Int)) (hs:CandidatesSorted students) (a b:Int)
    (ha:SubjectBlockStart students a) (hb:SubjectBlockStart students b) (he:CandidateSubject students a=CandidateSubject students b) : a=b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt|hgt
  · have :=start_before_different students hs b a hb ⟨ha.1.1,hlt⟩;omega
  · have :=start_before_different students hs a b ha ⟨hb.1.1,hgt⟩;omega

theorem contribution_nonneg (students:List (Int×Int)) (start k:Int) : 0≤SubjectContribution students start k := by
  unfold SubjectContribution
  split_ifs
  · exact le_max_left _ _
  · exact le_refl _

theorem completed_nonneg (students:List (Int×Int)) (processed k:Int) : 0≤CompletedContribution students processed k :=
  Finset.sum_nonneg (fun start _=>contribution_nonneg students start k)

theorem completed_zero (students:List (Int×Int)) (k:Int) : CompletedContribution students 0 k=0 := by
  unfold CompletedContribution
  rw[Finset.Ico_self,Finset.filter_empty,Finset.sum_empty]

theorem skill_sum_range (students:List (Int×Int)) (lo hi:Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength students) :
    SkillSum students lo hi=∑i∈Finset.Ico lo hi,CandidateSkill students i := by
  have hlen:Zlength (sublist lo hi students)=hi-lo := ListLib.Zlength_sublist lo hi students hl hh
  have he:SkillSum students lo hi=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength (sublist lo hi students)) (fun i=>(Znth i (sublist lo hi students) (0,0)).2) := SumLib.list_sum_map_as_Z_range_sum (0,0) Prod.snd _
  rw[he,hlen]
  calc
    _=SumLib.sum (fun i:Int=>0≤i ∧ i<hi-lo) (fun i=>CandidateSkill students (i+lo)) := by
      apply SumLib.sum_Z_range_ext
      intro i hi'
      rw[Znth_sublist (0,0) lo i hi students hl.1 hi']
      rfl
    _=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (CandidateSkill students) := by
      have hh:=SumLib.sum_Z_range_shift 0 (hi-lo) lo (CandidateSkill students)
      rw[Int.zero_add,show hi-lo+lo=hi by omega] at hh
      exact hh.symm
    _=_ := Fishing.range_finset_sum lo hi _

def PairIndexIso (p q:List (Int×Int)) : Prop := ∃f g:Int→Int,
  Zlength p=Zlength q ∧
  (∀i,0≤i ∧ i<Zlength p→(0≤f i ∧ f i<Zlength q) ∧ g (f i)=i ∧ Znth (f i) q (0,0)=Znth i p (0,0)) ∧
  (∀j,0≤j ∧ j<Zlength q→(0≤g j ∧ g j<Zlength p) ∧ f (g j)=j ∧ Znth (g j) p (0,0)=Znth j q (0,0))

theorem pair_iso_cons (p q:List (Int×Int)) (a:Int×Int) (h:PairIndexIso p q) : PairIndexIso (a::p) (a::q) := by
  rcases h with ⟨f,g,hlen,hf,hg⟩
  let f':=fun i:Int=>if i=0 then 0 else f (i-1)+1
  let g':=fun i:Int=>if i=0 then 0 else g (i-1)+1
  refine ⟨f',g',by rw[Zlength_cons,Zlength_cons,hlen],?_,?_⟩
  · intro i hi
    by_cases he:i=0
    · subst i
      change (0≤0 ∧ 0<Zlength (a::q)) ∧ 0=0 ∧ Znth 0 (a::q) (0,0)=Znth 0 (a::p) (0,0)
      rw[Znth0_cons,Znth0_cons]
      exact ⟨⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg q;omega⟩,rfl,rfl⟩
    · rw[Zlength_cons] at hi
      obtain ⟨hb,hinv,hread⟩:=hf (i-1) (by omega)
      have hne:f (i-1)+1≠0 := by omega
      dsimp only[f',g']
      rw[if_neg he,if_neg hne,Int.add_sub_cancel]
      refine ⟨⟨by omega,by rw[Zlength_cons];omega⟩,by rw[hinv];omega,?_⟩
      rw[Znth_cons (0,0) (f (i-1)+1) a q (by omega),Znth_cons (0,0) i a p (by omega),Int.add_sub_cancel]
      exact hread
  · intro j hj
    by_cases he:j=0
    · subst j
      change (0≤0 ∧ 0<Zlength (a::p)) ∧ 0=0 ∧ Znth 0 (a::p) (0,0)=Znth 0 (a::q) (0,0)
      rw[Znth0_cons,Znth0_cons]
      exact ⟨⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg p;omega⟩,rfl,rfl⟩
    · rw[Zlength_cons] at hj
      obtain ⟨hb,hinv,hread⟩:=hg (j-1) (by omega)
      have hne:g (j-1)+1≠0 := by omega
      dsimp only[f',g']
      rw[if_neg he,if_neg hne,Int.add_sub_cancel]
      refine ⟨⟨by omega,by rw[Zlength_cons];omega⟩,by rw[hinv];omega,?_⟩
      rw[Znth_cons (0,0) (g (j-1)+1) a p (by omega),Znth_cons (0,0) j a q (by omega),Int.add_sub_cancel]
      exact hread

theorem pair_iso_swap (a b:Int×Int) (p:List (Int×Int)) : PairIndexIso (a::b::p) (b::a::p) := by
  let f:=fun i:Int=>if i=0 then 1 else if i=1 then 0 else i
  have hgeneral:∀a b:Int×Int,∀i:Int,0≤i ∧ i<Zlength (a::b::p)→
      (0≤f i ∧ f i<Zlength (b::a::p)) ∧ f (f i)=i ∧ Znth (f i) (b::a::p) (0,0)=Znth i (a::b::p) (0,0) := by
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
      rw[Znth_cons (0,0) i y (x::p) (by omega),Znth_cons (0,0) i x (y::p) (by omega),Znth_cons (0,0) (i-1) x p (by omega),Znth_cons (0,0) (i-1) y p (by omega)]
  exact ⟨f,f,by rw[Zlength_cons,Zlength_cons,Zlength_cons,Zlength_cons],hgeneral a b,hgeneral b a⟩

theorem pair_iso_trans (p q r:List (Int×Int)) (hp:PairIndexIso p q) (hq:PairIndexIso q r) : PairIndexIso p r := by
  rcases hp with ⟨f,g,hpq,hf,hg⟩
  rcases hq with ⟨f',g',hqr,hf',hg'⟩
  refine ⟨fun i=>f' (f i),fun j=>g (g' j),hpq.trans hqr,?_,?_⟩
  · intro i hi
    have h1:=hf i hi;have h2:=hf' (f i) h1.1
    exact ⟨h2.1,by dsimp only;rw[h2.2.1,h1.2.1],h2.2.2.trans h1.2.2⟩
  · intro j hj
    have h1:=hg' j hj;have h2:=hg (g' j) h1.1
    exact ⟨h2.1,by dsimp only;rw[h2.2.1,h1.2.1],h2.2.2.trans h1.2.2⟩

theorem pair_permutation_iso (p q:List (Int×Int)) (hp:p.Perm q) : PairIndexIso p q := by
  induction hp with
  | nil => exact ⟨id,id,rfl,(fun i hi=>⟨hi,rfl,rfl⟩),(fun j hj=>⟨hj,rfl,rfl⟩)⟩
  | cons a hp ih => exact pair_iso_cons _ _ a ih
  | swap a b p => exact pair_iso_swap _ _ p
  | trans hp hq ihp ihq => exact pair_iso_trans _ _ _ ihp ihq


theorem subject_start_exists (students:List (Int×Int)) (i:Int) (hi:0≤i ∧ i<Zlength students) :
    ∃start,SubjectBlockStart students start ∧ start≤i ∧ CandidateSubject students start=CandidateSubject students i := by
  let s:=(Finset.Ico 0 (Zlength students)).filter (fun j=>CandidateSubject students j=CandidateSubject students i)
  have himem:i∈s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hi,rfl⟩
  have hne:s.Nonempty := ⟨i,himem⟩
  let start:=s.min' hne
  have hs:start∈s := Finset.min'_mem s hne
  have hsb:=Finset.mem_filter.mp hs
  have hbound:=Finset.mem_Ico.mp hsb.1
  have hstart:start≤i := Finset.min'_le s i himem
  refine ⟨start,⟨hbound,?_⟩,hstart,hsb.2⟩
  by_cases hz:start=0
  · exact Or.inl hz
  · right
    intro he
    have hm:start-1∈s := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),he.trans hsb.2⟩
    have hh:=Finset.min'_le s (start-1) hm
    omega

theorem subject_prefix_from_card (students:List (Int×Int)) (hs:CandidatesSorted students) (start:Int)
    (hb:SubjectBlockStart students start) (s:Finset Int)
    (hmem:∀i,i∈s→ (0≤i ∧ i<Zlength students) ∧ CandidateSubject students i=CandidateSubject students start)
    (hk:0<s.card) : SubjectHasK students start s.card := by
  have hlow:∀i,i∈s→ start≤i := by
    intro i hi
    have hh:=hmem i hi
    by_contra hbad
    have hl:=start_before_different students hs start i hb (by omega)
    omega
  have hsub:s⊆Finset.Ico start (Zlength students) := fun i hi=>Finset.mem_Ico.mpr ⟨hlow i hi,(hmem i hi).1.2⟩
  have hcard:=Finset.card_le_card hsub
  rw[Int.card_Ico] at hcard
  have hstart:=hb.1
  have hlen:start+s.card≤Zlength students := by omega
  refine ⟨hb,by omega,hlen,?_⟩
  intro t ht
  by_contra hne
  have hmono:=subject_monotone students hs start t hstart.1 ht.1 (by omega)
  have hlt:CandidateSubject students start<CandidateSubject students t := by omega
  have hsub':s⊆Finset.Ico start t := by
    intro i hi
    have hh:=hmem i hi
    have hlo:=hlow i hi
    apply Finset.mem_Ico.mpr
    refine ⟨hlo,?_⟩
    by_contra hbad
    have hh':=subject_monotone students hs t i (by omega) (by omega) hh.1.2
    omega
  have hc:=Finset.card_le_card hsub'
  rw[Int.card_Ico] at hc
  omega

theorem subject_topk (students:List (Int×Int)) (hs:CandidatesSorted students) (start:Int)
    (hb:SubjectBlockStart students start) (s:Finset Int)
    (hmem:∀i,i∈s→ (0≤i ∧ i<Zlength students) ∧ CandidateSubject students i=CandidateSubject students start)
    (hk:0<s.card) : (∑i∈s,CandidateSkill students i)≤SubjectContribution students start s.card := by
  have hhas:=subject_prefix_from_card students hs start hb s hmem hk
  have hne:s.Nonempty := Finset.card_pos.mp hk
  let last:=s.max' hne
  have hlast:last∈s := Finset.max'_mem s hne
  have hl:=hmem last hlast
  have hlow:∀i,i∈s→ start≤i := by
    intro i hi
    have hh:=hmem i hi
    by_contra hbad
    have hh':=start_before_different students hs start i hb (by omega)
    omega
  have hstart:=hb.1
  have hll:=hlow last hlast
  have hrange:∀i,i∈s→ start≤i ∧ i<last+1 := by
    intro i hi
    exact ⟨hlow i hi,by have :=Finset.le_max' s i hi;omega⟩
  have hmono:∀a b,start≤a→ a≤b→ b<last+1→ -CandidateSkill students a≤ -CandidateSkill students b := by
    intro a b ha hab hblast
    have hsa:=subject_between students hs start last a hstart.1 (by omega) hl.1.2 hl.2.symm
    have hsb:=subject_between students hs start last b hstart.1 (by omega) hl.1.2 hl.2.symm
    have hh:=skills_antitone students hs a b (by omega) hab (by omega) (hsa.trans hsb.symm)
    omega
  have hh:=Basket.interval_sum_lower s (fun i=>-CandidateSkill students i) start (last+1) hrange (by intro a b ha hab hb;dsimp only;exact hmono a b ha hab hb)
  rw[Finset.sum_neg_distrib,Finset.sum_neg_distrib] at hh
  unfold SubjectContribution
  rw[if_pos hhas]
  have hsum:=skill_sum_range students start (start+s.card) (by omega) hhas.2.2.1
  have hupper:=le_max_right 0 (SkillSum students start (start+s.card))
  rw[hsum] at hupper
  omega

theorem empty_delegation (students:List (Int×Int)) :
    ValidDelegation students (fun _=>False) ∧ DelegationSkill students (fun _=>False)=0 := by
  constructor
  · exact ⟨fun _ h=>False.elim h,1,by omega,fun _ ⟨_,h,_⟩=>False.elim h⟩
  · unfold DelegationSkill Selected
    rw[Finset.filter_false,Finset.sum_empty]

noncomputable def Starts (students:List (Int×Int)) : Finset Int :=
  (Finset.Ico 0 (Zlength students)).filter (SubjectBlockStart students)

noncomputable def SubjectGroup (students:List (Int×Int)) (s:Finset Int) (start:Int) : Finset Int :=
  s.filter (fun i=>CandidateSubject students i=CandidateSubject students start)

theorem group_partition_sum (students:List (Int×Int)) (hs:CandidatesSorted students) (s:Finset Int)
    (hbound:∀i,i∈s→ 0≤i ∧ i<Zlength students) (f:Int→Int) :
    (∑start∈Starts students,∑i∈SubjectGroup students s start,f i)=∑i∈s,f i := by
  simp only[SubjectGroup,Finset.sum_filter]
  rw[Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  obtain ⟨start,hstart,hsi,he⟩:=subject_start_exists students i (hbound i hi)
  have hm:start∈Starts students := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hstart.1,hstart⟩
  rw[Finset.sum_eq_single start]
  · rw[if_pos he.symm]
  · intro j hj hne
    apply if_neg
    intro he'
    exact hne (starts_unique students hs j start (Finset.mem_filter.mp hj).2 hstart (he'.symm.trans he.symm))
  · exact fun hn=>False.elim (hn hm)

theorem completed_upper (students:List (Int×Int)) (hs:CandidatesSorted students)
    (hn:1≤Zlength students) (chosen:Int→Prop) (hv:ValidDelegation students chosen) :
    ∃k,(1≤k ∧ k≤Zlength students) ∧ DelegationSkill students chosen≤CompletedContribution students (Zlength students) k := by
  let s:=Selected students chosen
  have hmem:∀i,i∈s→(0≤i ∧ i<Zlength students) ∧ chosen i := by
    intro i hi
    have hh:=Finset.mem_filter.mp hi
    exact ⟨Finset.mem_Ico.mp hh.1,hh.2⟩
  rcases s.eq_empty_or_nonempty with hempty|hne
  · refine ⟨1,⟨by omega,hn⟩,?_⟩
    change (∑i∈s,CandidateSkill students i)≤_
    rw[hempty,Finset.sum_empty]
    exact completed_nonneg _ _ _
  obtain ⟨size,hsize,heq⟩:=hv.2
  obtain ⟨i,hi⟩:=hne
  have hci:=heq (CandidateSubject students i) ⟨i,(hmem i hi).2,rfl⟩
  have hc: (SubjectSelected students chosen (CandidateSubject students i)).card ≤ (Finset.Ico 0 (Zlength students)).card := Finset.card_le_card (Finset.filter_subset _ _)
  rw[Int.card_Ico] at hc
  have hsizebound:size≤Zlength students := by omega
  refine ⟨size,⟨by omega,hsizebound⟩,?_⟩
  change (∑i∈s,CandidateSkill students i)≤_
  rw[←group_partition_sum students hs s (fun i hi=>(hmem i hi).1)]
  apply Finset.sum_le_sum
  intro start hstart
  have hb:SubjectBlockStart students start := (Finset.mem_filter.mp hstart).2
  let g:=SubjectGroup students s start
  rcases g.eq_empty_or_nonempty with hg|hg
  · change (∑i∈g,CandidateSkill students i)≤_
    rw[hg,Finset.sum_empty]
    exact contribution_nonneg _ _ _
  have hgm:∀i,i∈g→(0≤i ∧ i<Zlength students) ∧ CandidateSubject students i=CandidateSubject students start := by
    intro i hi
    have hh:=Finset.mem_filter.mp hi
    exact ⟨(hmem i hh.1).1,hh.2⟩
  have hge:g=SubjectSelected students chosen (CandidateSubject students start) := by
    ext i
    simp only[g,SubjectGroup,s,Selected,SubjectSelected,Finset.mem_filter,and_assoc]
  obtain ⟨j,hj⟩:=hg
  have hj':=Finset.mem_filter.mp hj
  have hcard: (g.card:Int)=size := by
    rw[hge]
    exact heq _ ⟨j,(hmem j hj'.1).2,hj'.2⟩
  have ht:=subject_topk students hs start hb g hgm (Finset.card_pos.mpr ⟨j,hj⟩)
  rw[hcard] at ht
  exact ht

noncomputable def PickedBlock (students:List (Int×Int)) (k start:Int) : Finset Int :=
  if SubjectHasK students start k ∧ 0<SkillSum students start (start+k) then Finset.Ico start (start+k) else ∅

noncomputable def Picked (students:List (Int×Int)) (k i:Int) : Prop :=
  ∃start,start∈Starts students ∧ i∈PickedBlock students k start

theorem picked_mem (students:List (Int×Int)) (k start i:Int) (hi:i∈PickedBlock students k start) :
    (0≤i ∧ i<Zlength students) ∧ CandidateSubject students i=CandidateSubject students start := by
  unfold PickedBlock at hi
  split_ifs at hi with h
  · have hb:=Finset.mem_Ico.mp hi
    have hh:=h.1
    exact ⟨by have :=hh.1.1;have :=hh.2.2.1;omega,hh.2.2.2 i hb⟩
  · exact False.elim (Finset.notMem_empty i hi)

theorem picked_group (students:List (Int×Int)) (hs:CandidatesSorted students) (k start:Int)
    (hb:SubjectBlockStart students start) :
    SubjectGroup students (Selected students (Picked students k)) start=PickedBlock students k start := by
  ext i
  constructor
  · intro hi
    obtain ⟨hi,he⟩:=Finset.mem_filter.mp hi
    obtain ⟨_,a,ha,hia⟩:=Finset.mem_filter.mp hi
    have hea:CandidateSubject students a=CandidateSubject students start := (picked_mem students k a i hia).2.symm.trans he
    have hae:=starts_unique students hs a start (Finset.mem_filter.mp ha).2 hb hea
    rw[hae] at hia
    exact hia
  · intro hi
    have hh:=picked_mem students k start i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hh.1,start,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hb.1,hb⟩,hi⟩,hh.2⟩

theorem picked_card (students:List (Int×Int)) (k start i:Int) (hk:0≤k)
    (hi:i∈PickedBlock students k start) : ((PickedBlock students k start).card:Int)=k := by
  unfold PickedBlock at hi ⊢
  split_ifs at hi ⊢ with h
  · rw[Int.card_Ico]
    omega
  · exact False.elim (Finset.notMem_empty i hi)

theorem picked_valid (students:List (Int×Int)) (hs:CandidatesSorted students) (k:Int) (hk:1≤k) :
    ValidDelegation students (Picked students k) := by
  refine ⟨?_,k,by omega,?_⟩
  · intro i ⟨start,_,hi⟩
    exact (picked_mem students k start i hi).1
  · intro subject ⟨i,⟨start,hstart,hi⟩,he⟩
    have hb:SubjectBlockStart students start := (Finset.mem_filter.mp hstart).2
    have hsubject:subject=CandidateSubject students start := he.symm.trans (picked_mem students k start i hi).2
    have hgroup:SubjectSelected students (Picked students k) subject=SubjectGroup students (Selected students (Picked students k)) start := by
      rw[hsubject]
      ext j
      simp only[SubjectSelected,SubjectGroup,Selected,Finset.mem_filter,and_assoc]
    rw[hgroup,picked_group students hs k start hb]
    exact picked_card students k start i (by omega) hi

theorem picked_score (students:List (Int×Int)) (k start:Int) :
    (∑i∈PickedBlock students k start,CandidateSkill students i)=SubjectContribution students start k := by
  unfold PickedBlock SubjectContribution
  by_cases hh:SubjectHasK students start k
  · rw[if_pos hh]
    by_cases hp:0<SkillSum students start (start+k)
    · rw[if_pos ⟨hh,hp⟩,max_eq_right (by omega)]
      exact (skill_sum_range students start (start+k) (by have :=hh.1.1;have :=hh.2.1;omega) hh.2.2.1).symm
    · rw[if_neg (fun h=>hp h.2),Finset.sum_empty,max_eq_left (by omega)]
  · rw[if_neg hh,if_neg (fun h=>hh h.1),Finset.sum_empty]

theorem completed_attainable (students:List (Int×Int)) (hs:CandidatesSorted students) (k:Int) (hk:1≤k) :
    ∃chosen,ValidDelegation students chosen ∧ DelegationSkill students chosen=CompletedContribution students (Zlength students) k := by
  refine ⟨Picked students k,picked_valid students hs k hk,?_⟩
  unfold DelegationSkill
  rw[←group_partition_sum students hs (Selected students (Picked students k)) (fun _ h=>Finset.mem_Ico.mp (Finset.mem_filter.mp h).1)]
  apply Finset.sum_congr rfl
  intro start hstart
  rw[picked_group students hs k start (Finset.mem_filter.mp hstart).2]
  exact picked_score students k start

theorem delegation_permutation (p q:List (Int×Int)) (hp:p.Perm q) (chosen:Int→Prop) (hv:ValidDelegation p chosen) :
    ∃chosen',ValidDelegation q chosen' ∧ DelegationSkill q chosen'=DelegationSkill p chosen := by
  obtain ⟨f,g,hlen,hf,hg⟩:=pair_permutation_iso p q hp
  let s:=Selected p chosen
  let t:=s.image f
  have hs:∀i,i∈s→ (0≤i ∧ i<Zlength p) ∧ chosen i := by
    intro i hi
    have h:=Finset.mem_filter.mp hi
    exact ⟨Finset.mem_Ico.mp h.1,h.2⟩
  have ht:∀j,j∈t→ 0≤j ∧ j<Zlength q := by
    intro j hj
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hj
    exact (hf i (hs i hi).1).1
  have hinj:∀i,0≤i ∧ i<Zlength p→ ∀j,0≤j ∧ j<Zlength p→ f i=f j→i=j := by
    intro i hi j hj he
    have h1:=(hf i hi).2.1
    have h2:=(hf j hj).2.1
    rw[he] at h1
    exact h1.symm.trans h2
  have hselected:Selected q (fun j=>j∈t)=t := by
    ext j
    simp only[Selected,Finset.mem_filter]
    exact ⟨fun h=>h.2,fun h=>⟨Finset.mem_Ico.mpr (ht j h),h⟩⟩
  have hgroup:∀subject,SubjectSelected q (fun j=>j∈t) subject=(SubjectSelected p chosen subject).image f := by
    intro subject
    ext j
    simp only[SubjectSelected,Finset.mem_filter,Finset.mem_Ico,Finset.mem_image]
    constructor
    · intro ⟨_,hjt,he⟩
      obtain ⟨i,hi,hij⟩:=Finset.mem_image.mp hjt
      have hval:CandidateSubject q (f i)=CandidateSubject p i := congrArg Prod.fst (hf i (hs i hi).1).2.2
      refine ⟨i,⟨(hs i hi).1,(hs i hi).2,?_⟩,hij⟩
      rw[←hval,hij]
      exact he
    · intro hj
      obtain ⟨i,hh,rfl⟩:=hj
      have hb:=hh.1
      have hval:CandidateSubject q (f i)=CandidateSubject p i := congrArg Prod.fst (hf i hb).2.2
      exact ⟨(hf i hb).1,Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hh.1,hh.2.1⟩,rfl⟩,hval.trans hh.2.2⟩
  refine ⟨fun j=>j∈t,⟨ht,?_⟩,?_⟩
  · obtain ⟨size,hsize,heq⟩:=hv.2
    refine ⟨size,hsize,?_⟩
    intro subject ⟨j,hj,he⟩
    obtain ⟨i,hi,hij⟩:=Finset.mem_image.mp hj
    have hval:CandidateSubject q (f i)=CandidateSubject p i := congrArg Prod.fst (hf i (hs i hi).1).2.2
    have hie:CandidateSubject p i=subject := by rw[←hval,hij];exact he
    rw[hgroup,Finset.card_image_of_injOn]
    · exact heq subject ⟨i,(hs i hi).2,hie⟩
    · intro a ha b hb hab
      exact hinj a (Finset.mem_Ico.mp (Finset.mem_filter.mp ha).1) b (Finset.mem_Ico.mp (Finset.mem_filter.mp hb).1) hab
  · unfold DelegationSkill
    rw[hselected]
    change (∑j∈s.image f,CandidateSkill q j)=∑i∈s,CandidateSkill p i
    rw[Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro i hi
      exact congrArg Prod.snd (hf i (hs i hi).1).2.2
    · intro a ha b hb hab
      exact hinj a (hs a ha).1 b (hs b hb).1 hab

theorem spec_permutation (p q:List (Int×Int)) (m answer:Int) (hp:p.Perm q) (hs:Spec m q answer) : Spec m p answer := by
  obtain ⟨chosen,hv,he⟩:=hs.1
  obtain ⟨chosen',hv',he'⟩:=delegation_permutation q p hp.symm chosen hv
  refine ⟨⟨chosen',hv',he'.trans he⟩,?_⟩
  intro chosen hv
  obtain ⟨chosen',hv',he'⟩:=delegation_permutation p q hp chosen hv
  rw[←he']
  exact hs.2 chosen' hv'

theorem final_spec (students:List (Int×Int)) (hs:CandidatesSorted students) (m:Int)
    (hn:1≤Zlength students) (totals:List Int) (answer:Int)
    (hout:CompetitionOuterState students (Zlength students) totals)
    (hmax:CompetitionAnswerPrefix totals (Zlength students) (Zlength students) answer) : Spec m students answer := by
  have ht:=hout.2.2.2
  refine ⟨?_,?_⟩
  · rcases hmax.2.2.2.1 with hz|⟨k,hk,he⟩
    · exact ⟨fun _=>False,(empty_delegation students).1,(empty_delegation students).2.trans hz.symm⟩
    · obtain ⟨chosen,hv,hskill⟩:=completed_attainable students hs k hk.1
      exact ⟨chosen,hv,hskill.trans ((ht k hk).symm.trans he.symm)⟩
  · intro chosen hv
    obtain ⟨k,hk,hupper⟩:=completed_upper students hs hn chosen hv
    rw[←ht k hk] at hupper
    exact hupper.trans (hmax.2.2.2.2 k hk)

theorem skill_sum_empty (students:List (Int×Int)) (start:Int) : SkillSum students start start=0 := by
  unfold SkillSum
  rw[Zsublist_nil students start start (by omega)]
  rfl

theorem skill_sum_step (students:List (Int×Int)) (start done:Int)
    (hb:0≤start ∧ start≤done) (hd:done<Zlength students) :
    SkillSum students start (done+1)=SkillSum students start done+CandidateSkill students done := by
  rw[skill_sum_range students start (done+1) (by omega) (by omega),skill_sum_range students start done hb (by omega)]
  rw[←Fishing.range_finset_sum,←Fishing.range_finset_sum]
  exact SumLib.sum_Z_range_extend_right start done (CandidateSkill students) hb.2

theorem inner_initial (students:List (Int×Int)) (start:Int) (totals:List Int)
    (ho:CompetitionOuterState students start totals) : CompetitionInnerState students start start 0 totals := by
  obtain ⟨hb,hlen,hzero,ht⟩:=ho
  refine ⟨hb.1.1,by omega,hb.1.2,hb,fun h=>False.elim (by omega),?_,hlen,hzero,?_⟩
  · exact (skill_sum_empty students start).symm
  · intro k hk
    rw[ht k hk,if_neg (by omega),Int.add_zero]

theorem inner_start (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals) (hd:start<Zlength students) : SubjectBlockStart students start := by
  refine ⟨⟨hi.1,hd⟩,?_⟩
  rcases hi.2.2.2.1.2 with hz|he|hne
  · exact Or.inl hz
  · omega
  · exact Or.inr hne

theorem inner_same_next (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals)
    (he:CandidateSubject students done=CandidateSubject students start) :
    ∀t,start≤t ∧ t<done+1→ CandidateSubject students t=CandidateSubject students start := by
  intro t ht
  by_cases hd:t<done
  · exact hi.2.2.2.2.1 (by omega) t ⟨ht.1,hd⟩
  · have htd:t=done := by omega
    rw[htd]
    exact he

theorem contribution_next (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals) (hd:done<Zlength students)
    (he:CandidateSubject students done=CandidateSubject students start) :
    SubjectContribution students start (done+1-start)=max 0 (pref+CandidateSkill students done) := by
  have hst:=hi.2.1
  have hhas:SubjectHasK students start (done+1-start) :=
    ⟨inner_start students start done pref totals hi (by omega),by omega,by omega,by
      intro t ht
      exact inner_same_next students start done pref totals hi he t (by omega)⟩
  unfold SubjectContribution
  rw[if_pos hhas,show start+(done+1-start)=done+1 by omega,skill_sum_step students start done ⟨hi.1,hst⟩ hd,←hi.2.2.2.2.2.1]

theorem inner_step (students:List (Int×Int)) (start done pref:Int) (totals totals':List Int)
    (hi:CompetitionInnerState students start done pref totals) (hd:done<Zlength students)
    (he:CandidateSubject students done=CandidateSubject students start)
    (hlen:Zlength totals'=Zlength students+1) (hz:Znth 0 totals' 0=0)
    (ht:∀k,1≤k ∧ k≤Zlength students→ Znth k totals' 0=Znth k totals 0+
      (if k=done+1-start then max 0 (pref+CandidateSkill students done) else 0)) :
    CompetitionInnerState students start (done+1) (pref+CandidateSkill students done) totals' := by
  have hc:=contribution_next students start done pref totals hi hd he
  obtain ⟨hstart,hst,hdone,hbound,hsame,hpref,hlenold,hzero,hold⟩:=hi
  refine ⟨hstart,by omega,by omega,hbound,fun _=>inner_same_next students start done pref totals ⟨hstart,hst,hdone,hbound,hsame,hpref,hlenold,hzero,hold⟩ he,?_,hlen,hz,?_⟩
  · rw[skill_sum_step students start done ⟨hstart,hst⟩ hd,hpref]
  · intro k hk
    rw[ht k hk,hold k hk]
    by_cases heq:k=done+1-start
    · subst k
      rw[if_pos rfl,if_neg (by omega),if_pos (by omega),hc]
      omega
    · rw[if_neg heq]
      split_ifs <;> omega

theorem inner_step_positive (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals) (hd:done<Zlength students)
    (he:CandidateSubject students done=CandidateSubject students start) (hp:0<pref+CandidateSkill students done) :
    CompetitionInnerState students start (done+1) (pref+CandidateSkill students done)
      (replace_Znth (done+1-start) (Znth (done+1-start) totals 0+(pref+CandidateSkill students done)) totals) := by
  have hstart:=hi.1;have hst:=hi.2.1
  have hlen:=hi.2.2.2.2.2.2.1
  have hb:0≤done+1-start ∧ done+1-start<Zlength totals := by omega
  apply inner_step students start done pref totals _ hi hd he
  · rw[Zlength_replace_Znth]
    exact hlen
  · rw[Znth_replace_Znth_Diff 0 totals _ 0 _ hb (by omega) (by omega)]
    exact hi.2.2.2.2.2.2.2.1
  · intro k hk
    by_cases heq:k=done+1-start
    · subst k
      rw[Znth_replace_Znth_Same 0 totals _ _ hb,if_pos rfl,max_eq_right (by omega)]
    · rw[Znth_replace_Znth_Diff 0 totals _ k _ hb (by omega) (Ne.symm heq),if_neg heq,Int.add_zero]

theorem inner_step_nonpositive (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals) (hd:done<Zlength students)
    (he:CandidateSubject students done=CandidateSubject students start) (hp:pref+CandidateSkill students done≤0) :
    CompetitionInnerState students start (done+1) (pref+CandidateSkill students done) totals := by
  apply inner_step students start done pref totals totals hi hd he hi.2.2.2.2.2.2.1 hi.2.2.2.2.2.2.2.1
  intro k hk
  rw[max_eq_left hp]
  split_ifs <;> omega

theorem no_start_inside (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals) (t:Int) (ht:start<t ∧ t<done) :
    ¬SubjectBlockStart students t := by
  have h1:=hi.2.2.2.2.1 (by omega) (t-1) (by omega)
  have h2:=hi.2.2.2.2.1 (by omega) t (by omega)
  intro hb
  rcases hb.2 with hz|hne
  · have :=hi.1;omega
  · exact hne (h1.trans h2.symm)

theorem completed_inner (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals) (hd:start<done) (k:Int) :
    CompletedContribution students done k=CompletedContribution students start k+SubjectContribution students start k := by
  have hb:=inner_start students start done pref totals hi (by have :=hi.2.2.1;omega)
  have he:(Finset.Ico 0 done).filter (SubjectBlockStart students)=insert start ((Finset.Ico 0 start).filter (SubjectBlockStart students)) := by
    ext t
    simp only[Finset.mem_filter,Finset.mem_Ico,Finset.mem_insert]
    constructor
    · intro ⟨ht,hb'⟩
      by_cases ht':t<start
      · exact Or.inr ⟨⟨ht.1,ht'⟩,hb'⟩
      · left
        by_contra hne
        exact no_start_inside students start done pref totals hi t (by omega) hb'
    · intro ht
      rcases ht with rfl|⟨ht,hb'⟩
      · exact ⟨⟨hi.1,hd⟩,hb⟩
      · exact ⟨by omega,hb'⟩
  unfold CompletedContribution
  rw[he,Finset.sum_insert]
  · omega
  · simp only[Finset.mem_filter,Finset.mem_Ico]
    omega

theorem inner_finish (students:List (Int×Int)) (start done pref:Int) (totals:List Int)
    (hi:CompetitionInnerState students start done pref totals)
    (hend:done=Zlength students ∨ CandidateSubject students done≠CandidateSubject students start) :
    CompetitionOuterState students done totals := by
  obtain ⟨hstart,hst,hdone,hbound,hsame,hpref,hlen,hzero,ht⟩:=hi
  have hfull:CompetitionInnerState students start done pref totals := ⟨hstart,hst,hdone,hbound,hsame,hpref,hlen,hzero,ht⟩
  by_cases he:start=done
  · subst done
    refine ⟨hbound,hlen,hzero,?_⟩
    intro k hk
    have hh:=ht k hk
    rw[if_neg (by omega),Int.add_zero] at hh
    exact hh
  have hsd:start<done := by omega
  refine ⟨⟨⟨by omega,hdone⟩,?_⟩,hlen,hzero,?_⟩
  · rcases hend with he|hne
    · exact Or.inr (Or.inl he)
    · right;right
      have hprev:=hsame hsd (done-1) (by omega)
      intro he
      exact hne (he.symm.trans hprev)
  · intro k hk
    rw[ht k hk,completed_inner students start done pref totals hfull hsd k]
    by_cases hk':1≤k ∧ k≤done-start
    · rw[if_pos hk']
    · rw[if_neg hk']
      have hz:SubjectContribution students start k=0 := by
        unfold SubjectContribution
        apply if_neg
        intro hh
        have hkbig:done<start+k := by omega
        rcases hend with he|hne
        · have :=hh.2.2.1;omega
        · exact hne (hh.2.2.2 done ⟨hst,hkbig⟩)
      rw[hz]

theorem answer_initial (totals:List Int) (n:Int) (hn:0≤n) (hlen:Zlength totals=n+1) : CompetitionAnswerPrefix totals n 0 0 :=
  ⟨hlen,⟨by omega,hn⟩,by omega,Or.inl rfl,fun _ hk=>False.elim (by omega)⟩

theorem answer_step_take (totals:List Int) (n done answer:Int)
    (hi:CompetitionAnswerPrefix totals n done answer) (hd:done<n) (ha:answer<Znth (done+1) totals 0) :
    CompetitionAnswerPrefix totals n (done+1) (Znth (done+1) totals 0) := by
  obtain ⟨hlen,hbound,hzero,hw,hu⟩:=hi
  refine ⟨hlen,by omega,by omega,Or.inr ⟨done+1,by omega,rfl⟩,?_⟩
  intro k hk
  by_cases he:k=done+1
  · rw[he]
  · exact (hu k (by omega)).trans (by omega)

theorem answer_step_keep (totals:List Int) (n done answer:Int)
    (hi:CompetitionAnswerPrefix totals n done answer) (hd:done<n) (ha:Znth (done+1) totals 0≤answer) :
    CompetitionAnswerPrefix totals n (done+1) answer := by
  obtain ⟨hlen,hbound,hzero,hw,hu⟩:=hi
  refine ⟨hlen,by omega,hzero,?_,?_⟩
  · rcases hw with hz|⟨k,hk,he⟩
    · exact Or.inl hz
    · exact Or.inr ⟨k,by omega,he⟩
  · intro k hk
    by_cases he:k=done+1
    · rw[he];exact ha
    · exact hu k (by omega)

theorem repeat_zero (n i:Int) : Znth i (List.replicate n.toNat (0:Int)) 0=0 := Znth_repeat 0 n.toNat i

theorem outer_initial (students:List (Int×Int)) :
    CompetitionOuterState students 0 (List.replicate (Zlength students+1).toNat (0:Int)) := by
  refine ⟨⟨⟨by omega,Zlength_nonneg students⟩,Or.inl rfl⟩,?_,repeat_zero _ _,?_⟩
  · change ((List.replicate (Zlength students+1).toNat (0:Int)).length:Int)=Zlength students+1
    rw[List.length_replicate]
    have :=Zlength_nonneg students
    omega
  · intro k hk
    rw[repeat_zero,completed_zero]

theorem candidate_bounds_permutation (p q:List (Int×Int)) (m:Int) (d:Int×Int) (hp:p.Perm q)
    (hb:∀i,0≤i ∧ i<Zlength p→ (1≤(Znth i p d).1 ∧ (Znth i p d).1≤m) ∧ (-10000≤(Znth i p d).2 ∧ (Znth i p d).2≤10000)) :
    ∀i,0≤i ∧ i<Zlength q→ (1≤(Znth i q d).1 ∧ (Znth i q d).1≤m) ∧ (-10000≤(Znth i q d).2 ∧ (Znth i q d).2≤10000) := by
  obtain ⟨f,g,hlen,hf,hg⟩:=pair_permutation_iso p q hp
  intro i hi
  obtain ⟨hb',hinv,hval⟩:=hg i hi
  have h:=hb (g i) hb'
  rw[Znth_indep p (g i) d (0,0) hb'] at h
  rw[Znth_indep q i d (0,0) hi,←hval]
  exact h

theorem spec_default_equiv (m:Int) (students:List (Int×Int)) (answer:Int) :
    Spec m students answer ↔ 0≤answer ∧
      (answer=0 ∨ ∃chosen,ValidDelegation students chosen ∧ DelegationSkill students chosen=answer) ∧
      ∀chosen,ValidDelegation students chosen→DelegationSkill students chosen≤answer := by
  constructor
  · intro hs
    have hh:=hs.2 (fun _=>False) (empty_delegation students).1
    rw[(empty_delegation students).2] at hh
    exact ⟨hh,Or.inr hs.1,hs.2⟩
  · intro ⟨_,hw,hu⟩
    refine ⟨?_,hu⟩
    rcases hw with hz|hw
    · exact ⟨fun _=>False,(empty_delegation students).1,(empty_delegation students).2.trans hz.symm⟩
    · exact hw

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P046_1082C_multi_subject_competition_lib
