import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
open AUXLib
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P
namespace LNDS
export SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib (snoc_length snoc_old snoc_last slice_length prefix_read)
end LNDS

def Pre (k:Int) (a:List Int) : Prop := (1≤k ∧ k≤200000) ∧ (1≤Zlength a ∧ Zlength a≤200000) ∧ Forall (fun x=> -1000000000≤x ∧ x≤1000000000) a
noncomputable def Triples (k:Int) (a:List Int) (m:Int) : Finset (Int×(Int×Int)) :=
  ((Finset.Ico 0 (Zlength a)).product ((Finset.Ico 0 (Zlength a)).product (Finset.Ico 0 (Zlength a)))).filter
    (fun q=>q.2.1<m ∧ q.1<q.2.1 ∧ q.2.1<q.2.2 ∧ Znth q.2.1 a 0=Znth q.1 a 0*k ∧ Znth q.2.2 a 0=Znth q.2.1 a 0*k)
noncomputable def TripleCount (k:Int) (a:List Int) (m:Int) : Int := (Triples k a m).card
noncomputable def Spec (k:Int) (a:List Int) (out:Int) : Prop := out=TripleCount k a (Zlength a)
def LowerBoundResult (xs:List Int) (x r:Int) : Prop := (0≤r ∧ r≤Zlength xs) ∧
  (∀i,0≤i ∧ i<r→Znth i xs 0<x) ∧ (∀i,r≤i ∧ i<Zlength xs→x≤Znth i xs 0)
def CompareResult (x y out:Int) : Prop := (x<y ∧ out= -1) ∨ (x=y ∧ out=0) ∨ (y<x ∧ out=1)
def KeyAt (keys:List Int) (x index:Int) : Prop := (0≤index ∧ index<Zlength keys) ∧ Znth index keys 0=x
def UniqueKeys (values keys:List Int) : Prop := increasing keys ∧
  (∀i,0≤i ∧ i<Zlength values→∃j,(0≤j ∧ j<Zlength keys) ∧ Znth i values 0=Znth j keys 0) ∧
  (∀j,0≤j ∧ j<Zlength keys→∃i,(0≤i ∧ i<Zlength values) ∧ Znth j keys 0=Znth i values 0) ∧
  (∀p q,(0≤p ∧ p<Zlength keys)→(0≤q ∧ q<Zlength keys)→Znth p keys 0=Znth q keys 0→p=q)
def CompressionState (sorted:List Int) (processed used:Int) (storage:List Int) : Prop :=
  (0≤processed ∧ processed≤Zlength sorted) ∧ (0≤used ∧ used≤processed) ∧ Zlength storage=Zlength sorted ∧
  UniqueKeys (sublist 0 processed sorted) (sublist 0 used storage) ∧
  (∀i,processed-1≤i ∧ i<Zlength sorted→Znth i storage 0=Znth i sorted 0)
noncomputable def Frequency (values:List Int) (lo hi x:Int) : Int :=
  ((Finset.Ico lo hi).filter (fun i=>Znth i values 0=x)).card
noncomputable def FrequencyProfile (values:List Int) (lo hi:Int) (keys counts:List Int) : Prop :=
  Zlength counts=Zlength keys ∧ (0≤lo ∧ lo≤hi) ∧ hi≤Zlength values ∧
  ∀j,0≤j ∧ j<Zlength keys→Znth j counts 0=Frequency values lo hi (Znth j keys 0)
noncomputable def RightBuildState (values:List Int) (processed:Int) (keys counts:List Int) : Prop :=
  FrequencyProfile values 0 processed keys counts
noncomputable def CountingState (k:Int) (values:List Int) (middle:Int) (keys left right:List Int) (answer:Int) : Prop :=
  FrequencyProfile values 0 middle keys left ∧ FrequencyProfile values middle (Zlength values) keys right ∧
  answer=TripleCount k values middle

theorem frequency_zero (a:List Int) (i x:Int) : Frequency a i i x=0 := by
  unfold Frequency
  simp only[Finset.Ico_self,Finset.filter_empty,Finset.card_empty,Int.natCast_zero]

theorem frequency_nonneg (a:List Int) (lo hi x:Int) : 0≤Frequency a lo hi x := Int.natCast_nonneg _

theorem frequency_bound (a:List Int) (lo hi x:Int) (h:lo≤hi) : Frequency a lo hi x≤hi-lo := by
  have hh:=Finset.card_filter_le (Finset.Ico lo hi) (fun i=>Znth i a 0=x)
  have hcard:(Finset.Ico lo hi).card=(hi-lo).toNat := Int.card_Ico lo hi
  unfold Frequency
  have hhInt:(((Finset.Ico lo hi).filter (fun i=>Znth i a 0=x)).card:Int)≤(Finset.Ico lo hi).card := Int.ofNat_le.mpr hh
  omega

theorem frequency_step_right (a:List Int) (lo hi x:Int) (h:lo≤hi) :
    Frequency a lo (hi+1) x=Frequency a lo hi x+if Znth hi a 0=x then 1 else 0 := by
  have hs:Finset.Ico lo (hi+1)=insert hi (Finset.Ico lo hi) := by
    ext i
    simp only[Finset.mem_Ico,Finset.mem_insert]
    omega
  unfold Frequency
  rw[hs,Finset.filter_insert]
  by_cases he:Znth hi a 0=x
  · rw[if_pos he,if_pos he,Finset.card_insert_of_notMem (by simp only[Finset.mem_filter,Finset.mem_Ico];omega)]
    omega
  · rw[if_neg he,if_neg he,Int.add_zero]

theorem frequency_step_left (a:List Int) (lo hi x:Int) (h:lo<hi) :
    Frequency a lo hi x=Frequency a (lo+1) hi x+if Znth lo a 0=x then 1 else 0 := by
  have hs:Finset.Ico lo hi=insert lo (Finset.Ico (lo+1) hi) := by
    ext i
    simp only[Finset.mem_Ico,Finset.mem_insert]
    omega
  unfold Frequency
  rw[hs,Finset.filter_insert]
  by_cases he:Znth lo a 0=x
  · rw[if_pos he,if_pos he,Finset.card_insert_of_notMem (by simp only[Finset.mem_filter,Finset.mem_Ico];omega)]
    omega
  · rw[if_neg he,if_neg he,Int.add_zero]

theorem lower_key (keys:List Int) (x r:Int) (hl:LowerBoundResult keys x r)
    (hx:∃j,(0≤j ∧ j<Zlength keys) ∧ Znth j keys 0=x) (ho:increasing keys) : KeyAt keys x r := by
  obtain ⟨j,hj,hv⟩:=hx
  have hjr:r≤j := by
    by_contra hn
    have hh:=hl.2.1 j ⟨hj.1,by omega⟩;omega
  have hr:0≤r ∧ r<Zlength keys := ⟨hl.1.1,by omega⟩
  have hle:=(mono_nondec_iff_increasing keys).mpr ho r j hr.1 hjr hj.2
  have hge:=hl.2.2 r ⟨le_refl _,hr.2⟩
  exact ⟨hr,by omega⟩


noncomputable def LeftPartners (k:Int) (a:List Int) (m:Int) : Finset Int :=
  (Finset.Ico 0 m).filter (fun i=>Znth m a 0=Znth i a 0*k)
noncomputable def RightPartners (k:Int) (a:List Int) (m:Int) : Finset Int :=
  (Finset.Ico (m+1) (Zlength a)).filter (fun j=>Znth j a 0=Znth m a 0*k)
noncomputable def MiddleTriples (k:Int) (a:List Int) (m:Int) : Finset (Int×(Int×Int)) :=
  ((LeftPartners k a m).product (RightPartners k a m)).image (fun p=>(p.1,(m,p.2)))

theorem triple_mem (k:Int) (a:List Int) (m:Int) (q:Int×(Int×Int)) :
    q∈Triples k a m ↔
    ((0≤q.1 ∧ q.1<Zlength a) ∧ (0≤q.2.1 ∧ q.2.1<Zlength a) ∧ (0≤q.2.2 ∧ q.2.2<Zlength a)) ∧
    q.2.1<m ∧ q.1<q.2.1 ∧ q.2.1<q.2.2 ∧ Znth q.2.1 a 0=Znth q.1 a 0*k ∧ Znth q.2.2 a 0=Znth q.2.1 a 0*k := by
  rcases q with ⟨i,j,t⟩
  simp only[Triples,Finset.mem_filter,Finset.product_eq_sprod,Finset.mem_product,Finset.mem_Ico]

theorem middle_mem (k:Int) (a:List Int) (m:Int) (q:Int×(Int×Int)) :
    q∈MiddleTriples k a m ↔ q.2.1=m ∧ (0≤q.1 ∧ q.1<m) ∧
    (m+1≤q.2.2 ∧ q.2.2<Zlength a) ∧ Znth m a 0=Znth q.1 a 0*k ∧ Znth q.2.2 a 0=Znth m a 0*k := by
  simp only[MiddleTriples,Finset.mem_image,Prod.exists,Finset.product_eq_sprod,Finset.mem_product,LeftPartners,RightPartners,
    Finset.mem_filter,Finset.mem_Ico]
  constructor
  · rintro ⟨i,j,⟨⟨hi,hv⟩,⟨hj,hw⟩⟩,rfl⟩
    exact ⟨rfl,hi,hj,hv,hw⟩
  · rintro ⟨he,hi,hj,hv,hw⟩
    refine ⟨q.1,q.2.2,⟨⟨hi,hv⟩,⟨hj,hw⟩⟩,?_⟩
    rcases q with ⟨i,j,t⟩
    dsimp only at he ⊢
    rw[he]

theorem triples_zero (k:Int) (a:List Int) : TripleCount k a 0=0 := by
  have he:Triples k a 0=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    have hh:=(triple_mem k a 0 q).mp hq
    omega
  rw[TripleCount,he,Finset.card_empty,Int.natCast_zero]

theorem triples_step (k:Int) (a:List Int) (m:Int) (hm:0≤m ∧ m<Zlength a) :
    TripleCount k a (m+1)=TripleCount k a m+
      ((LeftPartners k a m).card:Int)*(RightPartners k a m).card := by
  have hu:Triples k a (m+1)=Triples k a m ∪ MiddleTriples k a m := by
    ext q
    rw[Finset.mem_union,triple_mem,triple_mem,middle_mem]
    constructor
    · rintro ⟨hb,hj,hi,ht,hv,hw⟩
      by_cases he:q.2.1<m
      · exact Or.inl ⟨hb,he,hi,ht,hv,hw⟩
      · have heq:q.2.1=m := by omega
        refine Or.inr ⟨heq,⟨hb.1.1,by omega⟩,⟨by omega,hb.2.2.2⟩,?_,?_⟩
        · simpa only[heq] using hv
        · simpa only[heq] using hw
    · rintro (⟨hb,hj,hi,ht,hv,hw⟩|⟨he,hi,ht,hv,hw⟩)
      · exact ⟨hb,by omega,hi,ht,hv,hw⟩
      · rw[he]
        exact ⟨⟨⟨hi.1,by omega⟩,hm,⟨by omega,ht.2⟩⟩,by omega,hi.2,by omega,hv,hw⟩
  have hd:Disjoint (Triples k a m) (MiddleTriples k a m) := by
    apply Finset.disjoint_left.mpr
    intro q h1 h2
    have hh:=(triple_mem k a m q).mp h1
    have he:=((middle_mem k a m q).mp h2).1
    omega
  have hcard:(MiddleTriples k a m).card=(LeftPartners k a m).card*(RightPartners k a m).card := by
    unfold MiddleTriples
    rw[Finset.card_image_of_injective]
    · exact Finset.card_product _ _
    · rintro ⟨i,j⟩ ⟨i',j'⟩ he
      have h1:=congrArg Prod.fst he
      have h2:=congrArg (fun q:Int×(Int×Int)=>q.2.2) he
      simp only[Prod.mk.injEq]
      exact ⟨h1,h2⟩
  rw[TripleCount,hu,Finset.card_union_of_disjoint hd,hcard]
  simp only[Int.natCast_add,Int.natCast_mul,TripleCount]


theorem unique_empty : UniqueKeys [] [] := by
  refine ⟨True.intro,?_,?_,?_⟩
  · intro i hi;have hz:Zlength ([]:List Int)=0 := rfl;omega
  · intro j hj;have hz:Zlength ([]:List Int)=0 := rfl;omega
  · intro p q hp hq he;have hz:Zlength ([]:List Int)=0 := rfl;omega

theorem unique_skip (values keys:List Int) (x:Int) (hu:UniqueKeys values keys)
    (hx:∃j,(0≤j ∧ j<Zlength keys) ∧ x=Znth j keys 0) : UniqueKeys (values++[x]) keys := by
  refine ⟨hu.1,?_,?_,hu.2.2.2⟩
  · intro i hi
    have hn:=LNDS.snoc_length values x
    by_cases he:i=Zlength values
    · rw[he,LNDS.snoc_last];exact hx
    · rw[LNDS.snoc_old values x i (by omega)];exact hu.2.1 i (by omega)
  · intro j hj
    obtain ⟨i,hi,he⟩:=hu.2.2.1 j hj
    refine ⟨i,⟨hi.1,by rw[LNDS.snoc_length];omega⟩,?_⟩
    rw[LNDS.snoc_old values x i hi];exact he

theorem unique_append (values keys:List Int) (x:Int) (hu:UniqueKeys values keys)
    (hx:∀j,0≤j ∧ j<Zlength keys→Znth j keys 0<x) : UniqueKeys (values++[x]) (keys++[x]) := by
  have hvl:=LNDS.snoc_length values x
  have hkl:=LNDS.snoc_length keys x
  have hkv:=Zlength_nonneg keys
  have hvv:=Zlength_nonneg values
  refine ⟨?_,?_,?_,?_⟩
  · apply (mono_nondec_iff_increasing _).mp
    intro p q hp hpq hq
    by_cases he:q=Zlength keys
    · subst q;rw[LNDS.snoc_last]
      by_cases hpe:p=Zlength keys
      · subst p;rw[LNDS.snoc_last]
      · rw[LNDS.snoc_old keys x p (by omega)]
        exact le_of_lt (hx p (by omega))
    · rw[LNDS.snoc_old keys x p (by omega),LNDS.snoc_old keys x q (by omega)]
      exact (mono_nondec_iff_increasing keys).mpr hu.1 p q hp hpq (by omega)
  · intro i hi
    by_cases he:i=Zlength values
    · subst i;exact ⟨Zlength keys,⟨hkv,by omega⟩,by rw[LNDS.snoc_last,LNDS.snoc_last]⟩
    · obtain ⟨j,hj,hval⟩:=hu.2.1 i (by omega)
      exact ⟨j,⟨hj.1,by omega⟩,by rw[LNDS.snoc_old values x i (by omega),LNDS.snoc_old keys x j hj];exact hval⟩
  · intro j hj
    by_cases he:j=Zlength keys
    · subst j;exact ⟨Zlength values,⟨hvv,by omega⟩,by rw[LNDS.snoc_last,LNDS.snoc_last]⟩
    · obtain ⟨i,hi,hval⟩:=hu.2.2.1 j (by omega)
      exact ⟨i,⟨hi.1,by omega⟩,by rw[LNDS.snoc_old keys x j (by omega),LNDS.snoc_old values x i hi];exact hval⟩
  · intro p q hp hq he
    by_cases hpe:p=Zlength keys
    · subst p;rw[LNDS.snoc_last] at he
      by_contra hneq
      have hqb:0≤q ∧ q<Zlength keys := by omega
      rw[LNDS.snoc_old keys x q hqb] at he
      have hh:=hx q hqb;omega
    by_cases hqe:q=Zlength keys
    · subst q;rw[LNDS.snoc_last,LNDS.snoc_old keys x p (by omega)] at he
      have hh:=hx p (by omega);omega
    · rw[LNDS.snoc_old keys x p (by omega),LNDS.snoc_old keys x q (by omega)] at he
      exact hu.2.2.2 p q (by omega) (by omega) he

theorem key_eq_iff (values keys:List Int) (x index:Int) (hu:UniqueKeys values keys) (hx:KeyAt keys x index)
    (j:Int) (hj:0≤j ∧ j<Zlength keys) : Znth j keys 0=x ↔ j=index := by
  constructor
  · intro he;exact hu.2.2.2 j index hj hx.1 (he.trans hx.2.symm)
  · intro he;rw[he];exact hx.2

theorem frequency_profile_add (values keys counts:List Int) (lo hi index:Int)
    (hu:UniqueKeys values keys) (hf:FrequencyProfile values lo hi keys counts)
    (hx:KeyAt keys (Znth hi values 0) index) (hh:hi<Zlength values) :
    FrequencyProfile values lo (hi+1) keys (replace_Znth index (Znth index counts 0+1) counts) := by
  have hlen:=hf.1
  refine ⟨by rw[Zlength_replace_Znth];exact hf.1,⟨hf.2.1.1,by have :=hf.2.1.2;omega⟩,by omega,?_⟩
  intro j hj
  rw[frequency_step_right values lo hi _ hf.2.1.2]
  by_cases he:j=index
  · subst j
    rw[Znth_replace_Znth_Same 0 counts index _ (by have :=hx.1;omega),if_pos hx.2.symm,hf.2.2.2 index hj]
  · rw[Znth_replace_Znth_Diff 0 counts index j _ (by have :=hx.1;omega) (by omega) (Ne.symm he)]
    have hne:Znth hi values 0≠Znth j keys 0 := by
      intro hval;exact he ((key_eq_iff values keys _ index hu hx j hj).mp hval.symm)
    rw[if_neg hne,Int.add_zero];exact hf.2.2.2 j hj

theorem frequency_profile_remove (values keys counts:List Int) (lo hi index:Int)
    (hu:UniqueKeys values keys) (hf:FrequencyProfile values lo hi keys counts)
    (hx:KeyAt keys (Znth lo values 0) index) (hh:lo<hi) :
    FrequencyProfile values (lo+1) hi keys (replace_Znth index (Znth index counts 0-1) counts) := by
  have hlen:=hf.1
  refine ⟨by rw[Zlength_replace_Znth];exact hf.1,⟨by have :=hf.2.1.1;omega,by omega⟩,hf.2.2.1,?_⟩
  intro j hj
  have hold:=hf.2.2.2 j hj
  rw[frequency_step_left values lo hi _ hh] at hold
  by_cases he:j=index
  · subst j
    rw[Znth_replace_Znth_Same 0 counts index _ (by have :=hx.1;omega)]
    rw[if_pos hx.2.symm] at hold;omega
  · rw[Znth_replace_Znth_Diff 0 counts index j _ (by have :=hx.1;omega) (by omega) (Ne.symm he)]
    have hne:Znth lo values 0≠Znth j keys 0 := by
      intro hval;exact he ((key_eq_iff values keys _ index hu hx j hj).mp hval.symm)
    rw[if_neg hne,Int.add_zero] at hold;exact hold


theorem division_exact_iff (x y k:Int) (hk:k≠0) (hd:Z.rem x k=0) : x=y*k ↔ y=Z.quot x k := by
  constructor
  · intro he;rw[he];exact (Int.mul_tdiv_cancel y hk).symm
  · intro he;rw[he]
    exact (Int.tdiv_mul_cancel_of_tmod_eq_zero hd).symm

theorem left_factor (k:Int) (a:List Int) (m:Int) (hk:k≠0) (hd:Z.rem (Znth m a 0) k=0) :
    ((LeftPartners k a m).card:Int)=Frequency a 0 m (Z.quot (Znth m a 0) k) := by
  have he:LeftPartners k a m=(Finset.Ico 0 m).filter (fun i=>Znth i a 0=Z.quot (Znth m a 0) k) := by
    ext i
    simp only[LeftPartners,Finset.mem_filter]
    exact and_congr_right (fun _=>division_exact_iff _ _ k hk hd)
  rw[he];rfl

theorem left_factor_zero (k:Int) (a:List Int) (m:Int) (hd:Z.rem (Znth m a 0) k≠0) :
    LeftPartners k a m=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hh:Znth m a 0=Znth i a 0*k := (Finset.mem_filter.mp hi).2
  apply hd
  change Int.tmod (Znth m a 0) k=0
  apply Int.tmod_eq_zero_of_dvd
  exact ⟨Znth i a 0,by rw[hh,Int.mul_comm]⟩

theorem count_step (k:Int) (a:List Int) (m:Int) (hk:k≠0) (hm:0≤m ∧ m<Zlength a) :
    TripleCount k a (m+1)=TripleCount k a m+
      if Z.rem (Znth m a 0) k=0 then
        Frequency a 0 m (Z.quot (Znth m a 0) k)*Frequency a (m+1) (Zlength a) (Znth m a 0*k)
      else 0 := by
  rw[triples_step k a m hm]
  by_cases hd:Z.rem (Znth m a 0) k=0
  · rw[if_pos hd,left_factor k a m hk hd];rfl
  · rw[if_neg hd,left_factor_zero k a m hd,Finset.card_empty,Int.natCast_zero,Int.zero_mul]

theorem frequency_absent (a:List Int) (lo hi x:Int)
    (h:∀i,lo≤i ∧ i<hi→Znth i a 0≠x) : Frequency a lo hi x=0 := by
  have he:(Finset.Ico lo hi).filter (fun i=>Znth i a 0=x)=∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨hb,hv⟩:=Finset.mem_filter.mp hi
    exact h i (Finset.mem_Ico.mp hb) hv
  unfold Frequency
  rw[he,Finset.card_empty,Int.natCast_zero]

theorem frequency_missing_key (values keys:List Int) (lo hi x r:Int)
    (hu:UniqueKeys values keys) (hl:LowerBoundResult keys x r)
    (hb:0≤lo ∧ lo≤hi ∧ hi≤Zlength values)
    (hr:Zlength keys≤r ∨ Znth r keys 0≠x) : Frequency values lo hi x=0 := by
  apply frequency_absent
  intro i hi he
  obtain ⟨j,hj,hval⟩:=hu.2.1 i (by omega)
  have hk:=lower_key keys x r hl ⟨j,hj,hval.symm.trans he⟩ hu.1
  rcases hr with hr|hr
  · have hh:=hk.1;omega
  · exact hr hk.2

theorem profile_bounds (values keys counts:List Int) (lo hi:Int)
    (hf:FrequencyProfile values lo hi keys counts) :
    ∀j,0≤j ∧ j<Zlength keys→0≤Znth j counts 0 ∧ Znth j counts 0≤hi-lo := by
  intro j hj
  rw[hf.2.2.2 j hj]
  exact ⟨frequency_nonneg values lo hi _,frequency_bound values lo hi _ hf.2.1.2⟩

theorem frequency_profile_zero (values keys:List Int) (pos:Int) (hp:0≤pos ∧ pos≤Zlength values) :
    FrequencyProfile values pos pos keys (List.replicate keys.length (0:Int)) := by
  have hlen:Zlength (List.replicate keys.length (0:Int))=Zlength keys := by simp only[Zlength,List.length_replicate]
  refine ⟨hlen,⟨hp.1,le_refl _⟩,hp.2,?_⟩
  intro j hj
  rw[frequency_zero]
  exact Znth_repeat_lt 0 keys.length j 0 (by change 0≤j ∧ j<Int.ofNat keys.length;exact hj)

theorem counting_initial (values keys left right:List Int) (k:Int)
    (hl:FrequencyProfile values 0 0 keys left) (hr:FrequencyProfile values 0 (Zlength values) keys right) :
    CountingState k values 0 keys left right 0 := ⟨hl,hr,(triples_zero k values).symm⟩

theorem counting_final (values keys left right:List Int) (k ans:Int)
    (hc:CountingState k values (Zlength values) keys left right ans) : Spec k values ans := hc.2.2


theorem prefix_length (xs:List Int) (i:Int) (hi:0≤i ∧ i≤Zlength xs) : Zlength (sublist 0 i xs)=i := by
  have hh:=LNDS.slice_length xs 0 i ⟨by omega,hi.1⟩ hi.2
  omega

theorem prefix_snoc (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs) :
    sublist 0 (i+1) xs=sublist 0 i xs++[Znth i xs 0] := by
  have hlen:=prefix_length xs i (by omega)
  have hnext:=prefix_length xs (i+1) (by omega)
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨?_,?_⟩
  · change Zlength (sublist 0 (i+1) xs)=Zlength (sublist 0 i xs++[Znth i xs 0])
    rw[LNDS.snoc_length,hlen,hnext]
  · intro j hj
    change 0≤j ∧ j<Zlength (sublist 0 (i+1) xs) at hj
    change Znth j (sublist 0 (i+1) xs) 0=Znth j (sublist 0 i xs++[Znth i xs 0]) 0
    rw[LNDS.prefix_read xs (i+1) j (by omega)]
    by_cases he:j=i
    · rw[he]
      have hh:=LNDS.snoc_last (sublist 0 i xs) (Znth i xs 0)
      rw[hlen] at hh
      exact hh.symm
    · rw[LNDS.snoc_old _ _ j (by omega),LNDS.prefix_read xs i j (by omega)]

theorem prefix_replace (xs:List Int) (i x:Int) (hi:0≤i ∧ i<Zlength xs) :
    sublist 0 (i+1) (replace_Znth i x xs)=sublist 0 i xs++[x] := by
  have hlen:=prefix_length xs i (by omega)
  have hrepl:Zlength (replace_Znth i x xs)=Zlength xs := Zlength_replace_Znth xs i x
  have hnext:=prefix_length (replace_Znth i x xs) (i+1) (by omega)
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨?_,?_⟩
  · change Zlength (sublist 0 (i+1) (replace_Znth i x xs))=Zlength (sublist 0 i xs++[x])
    rw[LNDS.snoc_length,hlen,hnext]
  · intro j hj
    change 0≤j ∧ j<Zlength (sublist 0 (i+1) (replace_Znth i x xs)) at hj
    change Znth j (sublist 0 (i+1) (replace_Znth i x xs)) 0=Znth j (sublist 0 i xs++[x]) 0
    rw[LNDS.prefix_read _ (i+1) j (by omega)]
    by_cases he:j=i
    · rw[he,Znth_replace_Znth_Same 0 xs i x hi]
      have hh:=LNDS.snoc_last (sublist 0 i xs) x
      rw[hlen] at hh
      exact hh.symm
    · rw[Znth_replace_Znth_Diff 0 xs i j x hi (by omega) (Ne.symm he),LNDS.snoc_old _ _ j (by omega),LNDS.prefix_read xs i j (by omega)]

theorem compression_initial (sorted:List Int) : CompressionState sorted 0 0 sorted := by
  have he:sublist 0 0 sorted=[] := rfl
  refine ⟨⟨by omega,Zlength_nonneg sorted⟩,⟨by omega,by omega⟩,rfl,?_,?_⟩
  · rw[he];exact unique_empty
  · intro i hi;rfl

theorem compression_skip (sorted storage:List Int) (i used:Int)
    (hs:CompressionState sorted i used storage) (hi:0<i ∧ i<Zlength sorted)
    (he:Znth i storage 0=Znth (i-1) storage 0) : CompressionState sorted (i+1) used storage := by
  have ht:=hs.2.2.2.2
  have hlen:=hs.2.2.1
  have hu:=hs.2.2.2.1
  have hp:=prefix_length sorted i (by have h:=hs.1;omega)
  have hcur:=ht i (by omega)
  have hprev:=ht (i-1) (by omega)
  obtain ⟨j,hj,hval⟩:=hu.2.1 (i-1) (by omega)
  rw[LNDS.prefix_read sorted i (i-1) (by omega)] at hval
  refine ⟨⟨by omega,by omega⟩,⟨hs.2.1.1,by have h:=hs.2.1.2;omega⟩,hlen,?_,?_⟩
  · rw[prefix_snoc sorted i (by omega)]
    apply unique_skip _ _ _ hu
    exact ⟨j,hj,by rw[hcur,hprev] at he;exact he.trans hval⟩
  · intro j hj;exact ht j (by omega)

theorem compression_append (sorted storage:List Int) (i used:Int)
    (hs:CompressionState sorted i used storage) (hi:0≤i ∧ i<Zlength sorted) (ho:increasing sorted)
    (he:i=0 ∨ Znth i storage 0≠Znth (i-1) storage 0) :
    CompressionState sorted (i+1) (used+1) (replace_Znth used (Znth i storage 0) storage) := by
  have ht:=hs.2.2.2.2
  have hlen:=hs.2.2.1
  have hu:=hs.2.2.2.1
  have hused:=hs.2.1
  have hcur:=ht i (by omega)
  have hkeylen:=prefix_length storage used (by omega)
  have hvalen:=prefix_length sorted i (by omega)
  have hlt:∀j,0≤j ∧ j<Zlength (sublist 0 used storage)→Znth j (sublist 0 used storage) 0<Znth i sorted 0 := by
    intro j hj
    obtain ⟨p,hp,hv⟩:=hu.2.2.1 j hj
    rw[hvalen] at hp
    rw[LNDS.prefix_read sorted i p hp] at hv
    rcases he with hz|hne
    · omega
    · have hin:0<i := by
        by_contra hn
        omega
      have hprev:=ht (i-1) (by omega)
      have hmono:=(mono_nondec_iff_increasing sorted).mpr ho (i-1) i (by omega) (by omega) hi.2
      have hbefore:=(mono_nondec_iff_increasing sorted).mpr ho p (i-1) hp.1 (by omega) (by omega)
      rw[hcur,hprev] at hne
      omega
  refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,?_,?_,?_⟩
  · rw[Zlength_replace_Znth];exact hlen
  · rw[prefix_snoc sorted i hi,prefix_replace storage used _ (by omega),hcur]
    exact unique_append _ _ _ hu hlt
  · intro j hj
    have hjb:0≤j ∧ j<Zlength storage := by omega
    by_cases hje:used=j
    · rw[←hje,Znth_replace_Znth_Same 0 storage used _ (by omega)]
      have heq:used=i := by omega
      rw[heq,hcur]
    · rw[Znth_replace_Znth_Diff 0 storage used j _ (by omega) hjb hje]
      exact ht j (by omega)


theorem nth_mem (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs) : Znth i xs 0∈xs :=
  (Forall_Znth (fun x=>x∈xs) 0 xs).mp (Forall.iff_forall_mem.mpr (fun _ h=>h)) i hi

theorem mem_index (xs:List Int) (x:Int) (hx:x∈xs) : ∃i,(0≤i ∧ i<Zlength xs) ∧ Znth i xs 0=x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with he|hy
    · subst x;exact ⟨0,⟨by omega,by rw[Zlength_cons];have :=Zlength_nonneg ys;omega⟩,Znth0_cons 0 y ys⟩
    · obtain ⟨i,hi,hv⟩:=ih hy
      refine ⟨i+1,⟨by omega,by rw[Zlength_cons];omega⟩,?_⟩
      rw[Znth_cons 0 (i+1) y ys (by omega),Int.add_sub_cancel];exact hv

theorem unique_perm (values sorted keys:List Int) (hp:values.Perm sorted) (hu:UniqueKeys sorted keys) : UniqueKeys values keys := by
  refine ⟨hu.1,?_,?_,hu.2.2.2⟩
  · intro i hi
    obtain ⟨j,hj,hv⟩:=mem_index sorted (Znth i values 0) (hp.mem_iff.mp (nth_mem values i hi))
    obtain ⟨k,hk,he⟩:=hu.2.1 j hj
    exact ⟨k,hk,hv.symm.trans he⟩
  · intro k hk
    obtain ⟨j,hj,hv⟩:=hu.2.2.1 k hk
    obtain ⟨i,hi,he⟩:=mem_index values (Znth j sorted 0) (hp.mem_iff.mpr (nth_mem sorted j hj))
    exact ⟨i,hi,hv.trans he.symm⟩

theorem compression_final (values sorted storage:List Int) (used:Int)
    (hp:values.Perm sorted) (hs:CompressionState sorted (Zlength sorted) used storage) :
    UniqueKeys values (sublist 0 used storage) := by
  have hu:=hs.2.2.2.1
  have he:sublist 0 (Zlength sorted) sorted=sorted := sublist_self sorted (Zlength sorted) rfl
  rw[he] at hu
  exact unique_perm values sorted _ hp hu

theorem midpoint (lo hi:Int) (hl:0≤lo) (hr:lo<hi) : lo≤Z.quot (lo+hi) 2 ∧ Z.quot (lo+hi) 2<hi := by
  have he:Z.quot (lo+hi) 2=(lo+hi)/2 := Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[he];omega

theorem lower_left (values:List Int) (x mid:Int) (ho:increasing values)
    (hm:0≤mid ∧ mid<Zlength values) (hx:Znth mid values 0<x) :
    ∀i,0≤i ∧ i<mid+1→Znth i values 0<x := by
  intro i hi
  have hh:=(mono_nondec_iff_increasing values).mpr ho i mid hi.1 (by omega) hm.2
  omega

theorem lower_right (values:List Int) (x mid:Int) (ho:increasing values)
    (hm:0≤mid ∧ mid<Zlength values) (hx:x≤Znth mid values 0) :
    ∀i,mid≤i ∧ i<Zlength values→x≤Znth i values 0 := by
  intro i hi
  have hh:=(mono_nondec_iff_increasing values).mpr ho mid i hm.1 hi.1 hi.2
  omega

theorem triple_bounds (k:Int) (a:List Int) (m:Int) :
    0≤TripleCount k a m ∧ TripleCount k a m≤Zlength a*(Zlength a*Zlength a) := by
  have hc:=Finset.card_filter_le
    ((Finset.Ico 0 (Zlength a)).product ((Finset.Ico 0 (Zlength a)).product (Finset.Ico 0 (Zlength a))))
    (fun q:Int×(Int×Int)=>q.2.1<m ∧ q.1<q.2.1 ∧ q.2.1<q.2.2 ∧ Znth q.2.1 a 0=Znth q.1 a 0*k ∧ Znth q.2.2 a 0=Znth q.2.1 a 0*k)
  change (Triples k a m).card≤_ at hc
  simp only[Finset.product_eq_sprod,Finset.card_product,Int.card_Ico,Int.sub_zero] at hc
  have hci:((Triples k a m).card:Int)≤Int.ofNat ((Zlength a).toNat*((Zlength a).toNat*(Zlength a).toNat)) := Int.ofNat_le.mpr hc
  simp only[Int.natCast_mul,Int.toNat_of_nonneg (Zlength_nonneg a)] at hci
  exact ⟨Int.natCast_nonneg _,hci⟩

theorem answer_machine_bound (k:Int) (a:List Int) (m:Int) (hn:Zlength a≤200000) :
    0≤TripleCount k a m ∧ TripleCount k a m≤8000000000000000 := by
  have hh:=triple_bounds k a m
  have hz:=Zlength_nonneg a
  have hs:Zlength a*Zlength a≤200000*200000 := mul_le_mul hn hn hz (by omega)
  have hc:=mul_le_mul hn hs (mul_nonneg hz hz) (by omega : (0:Int)≤200000)
  exact ⟨hh.1,le_trans hh.2 hc⟩

theorem exact_quotient_bounds (x k:Int) (hx: -1000000000≤x ∧ x≤1000000000)
    (hk:1≤k) (hd:Z.rem x k=0) : -1000000000≤Z.quot x k ∧ Z.quot x k≤1000000000 := by
  have he:Z.quot x k*k=x := Int.tdiv_mul_cancel_of_tmod_eq_zero hd
  constructor
  · by_contra hn
    have hh:=mul_le_mul_of_nonpos_left hk (by omega : Z.quot x k≤0)
    nlinarith
  · by_contra hn
    have hh:=mul_le_mul_of_nonneg_left hk (by omega : 0≤Z.quot x k)
    nlinarith

theorem product_bounds (x k:Int) (hx: -1000000000≤x ∧ x≤1000000000)
    (hk:1≤k ∧ k≤200000) : -200000000000000≤x*k ∧ x*k≤200000000000000 := by
  have h1:=mul_le_mul_of_nonneg_right hx.1 (by omega : 0≤k)
  have h2:=mul_le_mul_of_nonneg_right hx.2 (by omega : 0≤k)
  constructor <;> nlinarith


theorem keys_bounds (values keys:List Int) (low high:Int) (hu:UniqueKeys values keys)
    (hv:∀i,0≤i ∧ i<Zlength values→low≤Znth i values 0 ∧ Znth i values 0≤high) :
    ∀j,0≤j ∧ j<Zlength keys→low≤Znth j keys 0 ∧ Znth j keys 0≤high := by
  intro j hj
  obtain ⟨i,hi,he⟩:=hu.2.2.1 j hj
  rw[he];exact hv i hi

theorem keys_nonempty (values keys:List Int) (hu:UniqueKeys values keys) (hn:0<Zlength values) : 0<Zlength keys := by
  obtain ⟨j,hj,he⟩:=hu.2.1 0 ⟨by omega,hn⟩
  omega

theorem current_positive (values keys counts:List Int) (i index:Int)
    (hf:FrequencyProfile values i (Zlength values) keys counts) (hi:i<Zlength values)
    (hx:KeyAt keys (Znth i values 0) index) : 1≤Znth index counts 0 := by
  rw[hf.2.2.2 index hx.1,hx.2,frequency_step_left values i (Zlength values) _ hi,if_pos rfl]
  have hh:=frequency_nonneg values (i+1) (Zlength values) (Znth i values 0)
  omega

theorem next_count_hit (values keys left right:List Int) (k i ans ix li ri:Int)
    (hu:UniqueKeys values keys) (hc:CountingState k values i keys left right ans)
    (hi:0≤i ∧ i<Zlength values) (hk:k≠0) (hx:KeyAt keys (Znth i values 0) ix)
    (hd:Z.rem (Znth i values 0) k=0)
    (hl:KeyAt keys (Z.quot (Znth i values 0) k) li) (hr:KeyAt keys (Znth i values 0*k) ri) :
    ans+Znth li left 0*Znth ri (replace_Znth ix (Znth ix right 0-1) right) 0=TripleCount k values (i+1) := by
  have hright:=frequency_profile_remove values keys right i (Zlength values) ix hu hc.2.1 hx hi.2
  rw[hc.1.2.2.2 li hl.1,hright.2.2.2 ri hr.1,hl.2,hr.2,count_step k values i hk hi,if_pos hd,hc.2.2]

theorem next_count_nondiv (values keys left right:List Int) (k i ans:Int)
    (hc:CountingState k values i keys left right ans) (hi:0≤i ∧ i<Zlength values) (hk:k≠0)
    (hd:Z.rem (Znth i values 0) k≠0) : ans=TripleCount k values (i+1) := by
  rw[count_step k values i hk hi,if_neg hd,Int.add_zero];exact hc.2.2

theorem next_count_miss_left (values keys left right:List Int) (k i ans li:Int)
    (hu:UniqueKeys values keys) (hc:CountingState k values i keys left right ans)
    (hi:0≤i ∧ i<Zlength values) (hk:k≠0)
    (hl:LowerBoundResult keys (Z.quot (Znth i values 0) k) li)
    (hm:Zlength keys≤li ∨ Znth li keys 0≠Z.quot (Znth i values 0) k) : ans=TripleCount k values (i+1) := by
  have hz:=frequency_missing_key values keys 0 i (Z.quot (Znth i values 0) k) li hu hl (by omega) hm
  rw[count_step k values i hk hi]
  by_cases hd:Z.rem (Znth i values 0) k=0
  · rw[if_pos hd,hz,Int.zero_mul,Int.add_zero];exact hc.2.2
  · rw[if_neg hd,Int.add_zero];exact hc.2.2

theorem next_count_miss_right (values keys left right:List Int) (k i ans ri:Int)
    (hu:UniqueKeys values keys) (hc:CountingState k values i keys left right ans)
    (hi:0≤i ∧ i<Zlength values) (hk:k≠0)
    (hr:LowerBoundResult keys (Znth i values 0*k) ri)
    (hm:Zlength keys≤ri ∨ Znth ri keys 0≠Znth i values 0*k) : ans=TripleCount k values (i+1) := by
  have hz:=frequency_missing_key values keys (i+1) (Zlength values) (Znth i values 0*k) ri hu hr (by omega) hm
  rw[count_step k values i hk hi]
  by_cases hd:Z.rem (Znth i values 0) k=0
  · rw[if_pos hd,hz,Int.mul_zero,Int.add_zero];exact hc.2.2
  · rw[if_neg hd,Int.add_zero];exact hc.2.2

theorem counting_step (values keys left right:List Int) (k i ans ix next:Int)
    (hu:UniqueKeys values keys) (hc:CountingState k values i keys left right ans)
    (hi:0≤i ∧ i<Zlength values) (hx:KeyAt keys (Znth i values 0) ix)
    (ha:next=TripleCount k values (i+1)) :
    CountingState k values (i+1) keys (replace_Znth ix (Znth ix left 0+1) left)
      (replace_Znth ix (Znth ix right 0-1) right) next :=
  ⟨frequency_profile_add values keys left 0 i ix hu hc.1 hx hi.2,
    frequency_profile_remove values keys right i (Zlength values) ix hu hc.2.1 hx hi.2,ha⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
