import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import MaxMinLib.MaxMin
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib
open AUXLib MaxMinLib

open SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
noncomputable def store_segment (base i:Int) (s:Int×Int):Assertion:=
  let p:=base+i*sizeof(struct "anonymous struct 1")
  ((&((p # "anonymous struct 1") ->ₛ "l")) # Int |-> s.1) **
  ((&((p # "anonymous struct 1") ->ₛ "r")) # Int |-> s.2)
noncomputable def undef_segment (base i:Int):Assertion:=
  let p:=base+i*sizeof(struct "anonymous struct 1")
  ((&((p # "anonymous struct 1") ->ₛ "l")) # Int |->_) **
  ((&((p # "anonymous struct 1") ->ₛ "r")) # Int |->_)
namespace SegArray
noncomputable def full (base n:Int) (xs:List (Int×Int)):Assertion:=naive_C_Rules.store_array store_segment base n xs
noncomputable def undef_full (base n:Int):Assertion:=naive_C_Rules.store_undef_array undef_segment base n
end SegArray
noncomputable def SegmentAllocationSize (size capacity:Int):Prop:=size=capacity*sizeof(struct "anonymous struct 1")

def AtMostOneSwap (before after:List Int):Prop:=
  after=before ∨ ∃i j,0≤i ∧ i<Zlength before ∧ 0≤j ∧ j<Zlength before ∧
    after=replace_Znth j (Znth i before 0) (replace_Znth i (Znth j before 0) before)
def PairDistancePrefix (a b:List Int) (n:Int):Int:=
  ((SumLib.Zrange 0 n).map (fun i=>|Znth i a 0-Znth i b 0|)).sum
def PairDistanceSum (a b:List Int):Int:=PairDistancePrefix a b (Zlength a)
def Pre (a b:List Int):Prop:=1≤Zlength a ∧ Zlength a≤200000 ∧ Zlength b=Zlength a ∧
  Forall (fun x=>1≤x ∧ x≤1000000000) a ∧ Forall (fun x=>1≤x ∧ x≤1000000000) b
def Spec (a b:List Int) (out:Int):Prop:=min_value_of_subset (·≤·) (AtMostOneSwap b) (PairDistanceSum a) out
def SegmentProper (s:Int×Int):Prop:=s.1<s.2
def SegmentsProper (xs:List (Int×Int)):Prop:=Forall SegmentProper xs
def SegmentsBounded (xs:List (Int×Int)):Prop:=Forall (fun s=>1≤s.1 ∧ s.1<s.2 ∧ s.2≤1000000000) xs
def SegmentsSortedByLeft (xs:List (Int×Int)):Prop:=∀i j,0≤i ∧ i≤j ∧ j<Zlength xs →
  (Znth i xs (0,0)).1≤(Znth j xs (0,0)).1
def IncreasingIntervals (a b:List Int) (n:Int):List (Int×Int):=
  ((SumLib.Zrange 0 n).filter (fun i=>decide (Znth i a 0<Znth i b 0))).map (fun i=>(Znth i a 0,Znth i b 0))
def DecreasingIntervals (a b:List Int) (n:Int):List (Int×Int):=IncreasingIntervals b a n
def SolverScanState (a b:List Int) (n base:Int) (inc dec:List (Int×Int)):Prop:=
  inc=IncreasingIntervals a b n ∧ dec=DecreasingIntervals a b n ∧ base=PairDistancePrefix a b n
def IntervalOverlap (s t:Int×Int):Int:=max 0 (min s.2 t.2-max s.1 t.1)
def DirectedOverlapCandidatePrefix (left right:List (Int×Int)) (n value:Int):Prop:=
  value=0 ∨ ∃i j,0≤i ∧ i<n ∧ 0≤j ∧ j<Zlength right ∧
    (Znth j right (0,0)).1≤(Znth i left (0,0)).1 ∧ value=IntervalOverlap (Znth i left (0,0)) (Znth j right (0,0))
def DirectedOverlapMaximumPrefix (left right:List (Int×Int)) (n best:Int):Prop:=
  max_value_of_subset (·≤·) (DirectedOverlapCandidatePrefix left right n) id best
def DirectedOverlapMaximum (left right:List (Int×Int)) (best:Int):Prop:=
  DirectedOverlapMaximumPrefix left right (Zlength left) best
def PrefixRightMaxima (xs:List (Int×Int)) (pref:List Int) (n:Int):Prop:=Zlength pref=n ∧
  ∀i,0≤i ∧ i<n → max_value_of_subset (·≤·) (fun j:Int=>0≤j ∧ j≤i)
    (fun j=>(Znth j xs (0,0)).2) (Znth i pref 0)
def UpperBoundBracket (xs:List (Int×Int)) (key lo hi:Int):Prop:=
  (∀j,0≤j ∧ j<lo → (Znth j xs (0,0)).1≤key) ∧
  ∀j,hi≤j ∧ j<Zlength xs → key<(Znth j xs (0,0)).1
def SwappingOverlapCandidate (a b:List Int) (value:Int):Prop:=value=0 ∨
  ∃s t,s∈IncreasingIntervals a b (Zlength a) ∧ t∈DecreasingIntervals a b (Zlength a) ∧ value=IntervalOverlap s t
def SwappingOverlapMaximum (a b:List Int) (best:Int):Prop:=
  max_value_of_subset (·≤·) (SwappingOverlapCandidate a b) id best

theorem maximum_iff {α:Type} (X:α→Prop) (f:α→Int) (n:Int):
    max_value_of_subset (·≤·) X f n ↔ (∃x,X x ∧ f x=n) ∧ ∀x,X x→f x≤n:=by
  constructor
  · rintro ⟨x,⟨hx,hb⟩,he⟩
    exact ⟨⟨x,hx,he⟩,fun y hy=>by rw[←he];exact hb y hy⟩
  · rintro ⟨⟨x,hx,he⟩,hb⟩
    exact ⟨x,⟨hx,fun y hy=>by rw[he];exact hb y hy⟩,he⟩
theorem overlap_nonneg (s t:Int×Int):0≤IntervalOverlap s t:=le_max_left _ _
theorem overlap_symm (s t:Int×Int):IntervalOverlap s t=IntervalOverlap t s:=by
  unfold IntervalOverlap
  rw[min_comm s.2 t.2, max_comm s.1 t.1]
theorem overlap_left_bound (s t:Int×Int) (hs:s.1<s.2):IntervalOverlap s t≤s.2-s.1:=by
  unfold IntervalOverlap
  omega
theorem bounded_nth (xs:List (Int×Int)) (i:Int) (d:Int×Int) (hb:SegmentsBounded xs)
    (hi:0≤i ∧ i<Zlength xs):1≤(Znth i xs d).1 ∧ (Znth i xs d).1<(Znth i xs d).2 ∧ (Znth i xs d).2≤1000000000:=by
  exact (Forall_Znth _ d xs).mp hb i hi
theorem prefix_value_bounds (xs:List (Int×Int)) (pref:List Int) (n i:Int)
    (hl:Zlength xs=n) (hb:SegmentsBounded xs) (hp:PrefixRightMaxima xs pref n) (hi:0≤i ∧ i<n):
    1≤Znth i pref 0 ∧ Znth i pref 0≤1000000000:=by
  obtain ⟨⟨j,hj,he⟩,hmax⟩:=(maximum_iff _ _ _).mp (hp.2 i hi)
  have hjb:=bounded_nth xs j (0,0) hb (by omega)
  omega
theorem prefix_nil (xs:List (Int×Int)):PrefixRightMaxima xs [] 0:=by
  refine ⟨rfl,?_⟩;intro i hi;omega
theorem directed_zero (left right:List (Int×Int)):DirectedOverlapMaximumPrefix left right 0 0:=by
  apply (maximum_iff _ _ _).mpr
  refine ⟨⟨0,Or.inl rfl,rfl⟩,?_⟩
  intro v hv
  rcases hv with he|⟨i,j,hi,hi',hj,hj',hleft,he⟩
  · exact le_of_eq he
  · omega
theorem bracket_initial (xs:List (Int×Int)) (key:Int):UpperBoundBracket xs key 0 (Zlength xs):=by
  constructor <;> intro j hj <;> omega
theorem bracket_lo (xs:List (Int×Int)) (key lo hi mid:Int) (hs:SegmentsSortedByLeft xs)
    (hb:UpperBoundBracket xs key lo hi) (hm:0≤mid ∧ mid<Zlength xs) (hle:(Znth mid xs (0,0)).1≤key):
    UpperBoundBracket xs key (mid+1) hi:=by
  refine ⟨?_,hb.2⟩
  intro j hj
  have hh:=hs j mid (by omega)
  omega
theorem bracket_hi (xs:List (Int×Int)) (key lo hi mid:Int) (hs:SegmentsSortedByLeft xs)
    (hb:UpperBoundBracket xs key lo hi) (hm:0≤mid) (hgt:key<(Znth mid xs (0,0)).1):
    UpperBoundBracket xs key lo mid:=by
  refine ⟨hb.1,?_⟩
  intro j hj
  have hh:=hs mid j (by omega)
  omega

theorem nth_mem {α:Type} (xs:List α) (i:Int) (d:α) (hi:0≤i ∧ i<Zlength xs):Znth i xs d∈xs:=by
  have hn:i.toNat<xs.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hi;omega
  simpa only[Znth,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hn,Option.getD_some] using List.getElem_mem hn
theorem mem_nth {α:Type} (xs:List α) (x d:α) (hx:x∈xs):∃i,0≤i ∧ i<Zlength xs ∧ Znth i xs d=x:=by
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hx
  refine ⟨(i:Int),by omega,by simp only[Zlength,Int.ofNat_eq_coe];omega,?_⟩
  simpa only[Znth,Int.toNat_natCast,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some] using he
theorem nth_append_left {α:Type} (xs ys:List α) (i:Int) (d:α) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs++ys) d=Znth i xs d:=by
  exact ListLib.app_Znth1 d xs ys i hi
theorem nth_append_last {α:Type} (xs:List α) (x d:α):Znth (Zlength xs) (xs++[x]) d=x:=by
  simp only[Znth,Zlength,Int.ofNat_eq_coe,Int.toNat_natCast,List.getD_eq_getElem?_getD,List.getElem?_append_right (show xs.length≤xs.length from le_refl _),Nat.sub_self,List.getElem?_cons_zero,Option.getD_some]
theorem prefix_snoc (xs:List (Int×Int)) (pref:List Int) (i x:Int)
    (hp:PrefixRightMaxima xs pref i) (hi:0≤i)
    (hx:(x=(Znth i xs (0,0)).2 ∨ (0<i ∧ x=Znth (i-1) pref 0)))
    (hn:(Znth i xs (0,0)).2≤x) (ho:0<i→Znth (i-1) pref 0≤x):
    PrefixRightMaxima xs (pref++[x]) (i+1):=by
  have hplen:=hp.1
  refine ⟨by simp only[Zlength_app,Zlength_cons,Zlength_nil,hplen];omega,?_⟩
  intro k hk
  by_cases hki:k<i
  · rw[nth_append_left pref [x] k 0 (by omega)]
    exact hp.2 k ⟨hk.1,hki⟩
  · have he:k=i:=by omega
    subst k
    rw[←hp.1,nth_append_last]
    apply (maximum_iff _ _ _).mpr
    constructor
    · rcases hx with hx|⟨hip,hx⟩
      · exact ⟨i,⟨hi,by omega⟩,hx.symm⟩
      · obtain ⟨⟨j,hj,he⟩,_⟩:=(maximum_iff _ _ _).mp (hp.2 (i-1) (by omega))
        exact ⟨j,⟨hj.1,by omega⟩,he.trans hx.symm⟩
    · intro j hj
      by_cases hji:j=i
      · subst j;exact hn
      · have hip:0<i:=by omega
        have hh:=((maximum_iff _ _ _).mp (hp.2 (i-1) (by omega))).2 j (by omega)
        exact le_trans hh (ho hip)
theorem directed_extend (left right:List (Int×Int)) (i v:Int)
    (hv:DirectedOverlapCandidatePrefix left right i v):DirectedOverlapCandidatePrefix left right (i+1) v:=by
  rcases hv with he|⟨k,j,hk,hki,hj,hjn,hguard,he⟩
  · exact Or.inl he
  · exact Or.inr ⟨k,j,hk,by omega,hj,hjn,hguard,he⟩
theorem directed_member_bound (left right:List (Int×Int)) (i best:Int)
    (hm:DirectedOverlapMaximumPrefix left right i best):
    DirectedOverlapCandidatePrefix left right i best ∧ ∀v,DirectedOverlapCandidatePrefix left right i v→v≤best:=by
  obtain ⟨⟨v,hv,he⟩,hb⟩:=(maximum_iff _ _ _).mp hm
  dsimp only[id] at he hb
  exact ⟨he ▸ hv,hb⟩
theorem directed_step (left right:List (Int×Int)) (i best target:Int)
    (hm:DirectedOverlapMaximumPrefix left right i best) (hb:best≤target)
    (ht:DirectedOverlapCandidatePrefix left right (i+1) target)
    (hn:∀j,0≤j ∧ j<Zlength right → (Znth j right (0,0)).1≤(Znth i left (0,0)).1 →
      IntervalOverlap (Znth i left (0,0)) (Znth j right (0,0))≤target):
    DirectedOverlapMaximumPrefix left right (i+1) target:=by
  have hprev:=directed_member_bound left right i best hm
  apply (maximum_iff _ _ _).mpr
  refine ⟨⟨target,ht,rfl⟩,?_⟩
  intro v hv
  change v≤target
  rcases hv with he|⟨k,j,hk,hki,hj,hjn,hguard,he⟩
  · have hh:=hprev.2 0 (Or.inl rfl);omega
  · by_cases hki':k<i
    · have hh:=hprev.2 v (Or.inr ⟨k,j,hk,hki',hj,hjn,hguard,he⟩);omega
    · have hke:k=i:=by omega
      subst k
      rw[he];exact hn j ⟨hj,hjn⟩ hguard
theorem right_prefix (right sorted:List (Int×Int)) (pref:List Int) (n lo key:Int)
    (hperm:right.Perm sorted) (hp:PrefixRightMaxima sorted pref n)
    (hb:UpperBoundBracket sorted key lo lo) (hlen:Zlength sorted=n) (hlo:0<lo ∧ lo≤n):
    (∃j,0≤j ∧ j<Zlength right ∧ (Znth j right (0,0)).1≤key ∧ (Znth j right (0,0)).2=Znth (lo-1) pref 0) ∧
    (∀j,0≤j ∧ j<Zlength right → (Znth j right (0,0)).1≤key → (Znth j right (0,0)).2≤Znth (lo-1) pref 0):=by
  obtain ⟨⟨k,hk,he⟩,hmax⟩:=(maximum_iff _ _ _).mp (hp.2 (lo-1) (by omega))
  constructor
  · have hmem:Znth k sorted (0,0)∈right:=hperm.mem_iff.mpr (nth_mem sorted k (0,0) (by omega))
    obtain ⟨j,hj,hjn,hje⟩:=mem_nth right _ (0,0) hmem
    refine ⟨j,hj,hjn,?_,?_⟩
    · rw[hje];exact hb.1 k (by omega)
    · rw[hje];exact he
  · intro j hj hguard
    obtain ⟨k',hk',hkn,hke⟩:=mem_nth sorted _ (0,0) (hperm.mem_iff.mp (nth_mem right j (0,0) hj))
    have hkl:k'<lo:=by
      by_contra hnot
      have hh:=hb.2 k' (by omega)
      rw[hke] at hh;omega
    have hh:=hmax k' ⟨hk',by omega⟩
    simpa only[hke] using hh
theorem directed_empty_step (left right sorted:List (Int×Int)) (i best:Int)
    (hperm:right.Perm sorted) (hb:UpperBoundBracket sorted (Znth i left (0,0)).1 0 0)
    (hm:DirectedOverlapMaximumPrefix left right i best):DirectedOverlapMaximumPrefix left right (i+1) best:=by
  apply directed_step left right i best best hm (by omega)
    (directed_extend left right i best (directed_member_bound left right i best hm).1)
  intro j hj hguard
  obtain ⟨k,hk,hkn,he⟩:=mem_nth sorted _ (0,0) (hperm.mem_iff.mp (nth_mem right j (0,0) hj))
  have hh:=hb.2 k ⟨hk,hkn⟩
  rw[he] at hh;omega

theorem directed_scan_step (left right sorted:List (Int×Int)) (pref:List Int) (n i lo best:Int)
    (hperm:right.Perm sorted) (hp:PrefixRightMaxima sorted pref n)
    (hb:UpperBoundBracket sorted (Znth i left (0,0)).1 lo lo)
    (hlen:Zlength sorted=n) (hlo:0<lo ∧ lo≤n) (hi:0≤i)
    (hm:DirectedOverlapMaximumPrefix left right i best):
    DirectedOverlapMaximumPrefix left right (i+1)
      (max best (max 0 (min (Znth i left (0,0)).2 (Znth (lo-1) pref 0)-(Znth i left (0,0)).1))):=by
  obtain ⟨⟨j,hj,hjn,hguard,he⟩,hbound⟩:=right_prefix right sorted pref n lo _ hperm hp hb hlen hlo
  let c:=max 0 (min (Znth i left (0,0)).2 (Znth (lo-1) pref 0)-(Znth i left (0,0)).1)
  have hc:IntervalOverlap (Znth i left (0,0)) (Znth j right (0,0))=c:=by
    unfold IntervalOverlap c
    rw[max_eq_left hguard,he]
  apply directed_step left right i best (max best c) hm (le_max_left _ _)
  · by_cases hcb:c≤best
    · rw[max_eq_left hcb]
      exact directed_extend left right i best (directed_member_bound left right i best hm).1
    · rw[max_eq_right (by omega)]
      exact Or.inr ⟨i,j,hi,by omega,hj,hjn,hguard,hc.symm⟩
  · intro k hk hg
    have hh:=hbound k hk hg
    unfold IntervalOverlap c
    rw[max_eq_left hg]
    omega
theorem directed_full_iff (left right:List (Int×Int)) (v:Int):
    DirectedOverlapCandidatePrefix left right (Zlength left) v ↔
    v=0 ∨ ∃s t,s∈left ∧ t∈right ∧ t.1≤s.1 ∧ v=IntervalOverlap s t:=by
  constructor
  · intro hv
    rcases hv with he|⟨i,j,hi,hin,hj,hjn,hg,he⟩
    · exact Or.inl he
    · exact Or.inr ⟨_,_,nth_mem left i (0,0) ⟨hi,hin⟩,nth_mem right j (0,0) ⟨hj,hjn⟩,hg,he⟩
  · intro hv
    rcases hv with he|⟨s,t,hs,ht,hg,he⟩
    · exact Or.inl he
    · obtain ⟨i,hi,hin,hie⟩:=mem_nth left s (0,0) hs
      obtain ⟨j,hj,hjn,hje⟩:=mem_nth right t (0,0) ht
      exact Or.inr ⟨i,j,hi,hin,hj,hjn,by simpa only[hie,hje] using hg,by simpa only[hie,hje] using he⟩
theorem directed_perm_left (left sorted right:List (Int×Int)) (best:Int) (hp:left.Perm sorted)
    (hm:DirectedOverlapMaximum left right best):DirectedOverlapMaximum sorted right best:=by
  have he:∀v,DirectedOverlapCandidatePrefix left right (Zlength left) v ↔ DirectedOverlapCandidatePrefix sorted right (Zlength sorted) v:=by
    intro v
    rw[directed_full_iff,directed_full_iff]
    constructor
    · rintro (hz|⟨s,t,hs,ht,hg,hv⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨s,t,hp.mem_iff.mp hs,ht,hg,hv⟩
    · rintro (hz|⟨s,t,hs,ht,hg,hv⟩)
      · exact Or.inl hz
      · exact Or.inr ⟨s,t,hp.mem_iff.mpr hs,ht,hg,hv⟩
  have hh:=directed_member_bound left right (Zlength left) best hm
  apply (maximum_iff _ _ _).mpr
  exact ⟨⟨best,(he best).mp hh.1,rfl⟩,fun v hv=>hh.2 v ((he v).mpr hv)⟩
theorem directed_empty_left (right:List (Int×Int)):DirectedOverlapMaximum [] right 0:=directed_zero [] right
theorem directed_empty_right (left:List (Int×Int)):DirectedOverlapMaximum left [] 0:=by
  apply (maximum_iff _ _ _).mpr
  refine ⟨⟨0,Or.inl rfl,rfl⟩,?_⟩
  intro v hv
  rcases hv with hz|⟨i,j,hi,hin,hj,hjn,hg,he⟩
  · exact le_of_eq hz
  · change j<0 at hjn;omega
theorem swapping_from_directed (a b:List Int) (inc dec:List (Int×Int)) (x y:Int)
    (hinc:inc=IncreasingIntervals a b (Zlength a)) (hdec:dec=DecreasingIntervals a b (Zlength a))
    (hx:DirectedOverlapMaximum inc dec x) (hy:DirectedOverlapMaximum dec inc y):
    SwappingOverlapMaximum a b (max x y):=by
  have hxm:=directed_member_bound inc dec (Zlength inc) x hx
  have hym:=directed_member_bound dec inc (Zlength dec) y hy
  have hxc:SwappingOverlapCandidate a b x:=by
    rcases (directed_full_iff inc dec x).mp hxm.1 with hz|⟨s,t,hs,ht,hg,he⟩
    · exact Or.inl hz
    · exact Or.inr ⟨s,t,hinc ▸ hs,hdec ▸ ht,he⟩
  have hyc:SwappingOverlapCandidate a b y:=by
    rcases (directed_full_iff dec inc y).mp hym.1 with hz|⟨s,t,hs,ht,hg,he⟩
    · exact Or.inl hz
    · exact Or.inr ⟨t,s,hinc ▸ ht,hdec ▸ hs,he.trans (overlap_symm s t)⟩
  apply (maximum_iff _ _ _).mpr
  refine ⟨⟨max x y,?_,rfl⟩,?_⟩
  · by_cases hxy:x≤y
    · simpa only[max_eq_right hxy] using hyc
    · simpa only[max_eq_left (show y≤x from by omega)] using hxc
  · intro v hv
    change v≤max x y
    rcases hv with hz|⟨s,t,hs,ht,he⟩
    · have hh:=hxm.2 0 (Or.inl rfl);omega
    · have hsi:s∈inc:=hinc.symm ▸ hs
      have htd:t∈dec:=hdec.symm ▸ ht
      by_cases hg:t.1≤s.1
      · have hh:=hxm.2 v ((directed_full_iff inc dec v).mpr (Or.inr ⟨s,t,hsi,htd,hg,he⟩));omega
      · have hh:=hym.2 v ((directed_full_iff dec inc v).mpr (Or.inr ⟨t,s,htd,hsi,by omega,he.trans (overlap_symm s t)⟩));omega

theorem range_snoc (i:Int) (hi:0≤i):SumLib.Zrange 0 (i+1)=SumLib.Zrange 0 i++[i]:=by
  unfold SumLib.Zrange
  have he:(i+1-0).toNat=(i-0).toNat+1:=by omega
  rw[he,SumLib.Zrange_aux_app]
  have hh:0+Int.ofNat (i-0).toNat=i:=by simp only[Int.ofNat_eq_coe];omega
  simp only[hh,SumLib.Zrange_aux,List.nil_append]
theorem scan_init (a b:List Int):SolverScanState a b 0 0 [] []:=by
  exact ⟨rfl,rfl,rfl⟩
theorem scan_step (a b:List Int) (i base:Int) (inc dec:List (Int×Int)) (hi:0≤i)
    (hs:SolverScanState a b i base inc dec):
    SolverScanState a b (i+1) (base+|Znth i a 0-Znth i b 0|)
      (if Znth i a 0<Znth i b 0 then inc++[(Znth i a 0,Znth i b 0)] else inc)
      (if Znth i b 0<Znth i a 0 then dec++[(Znth i b 0,Znth i a 0)] else dec):=by
  obtain ⟨hinc,hdec,hbase⟩:=hs
  refine ⟨?_,?_,?_⟩
  · unfold IncreasingIntervals
    rw[range_snoc i hi,List.filter_append,List.map_append]
    by_cases ht:Znth i a 0<Znth i b 0
    · simp only[ht,decide_true,List.filter_cons_of_pos,List.filter_nil,List.map_cons,List.map_nil,if_true,hinc,IncreasingIntervals]
    · simp only[ht,decide_false,List.filter_cons,Bool.false_eq_true,if_false,List.filter_nil,List.map_nil,List.append_nil,if_false,hinc,IncreasingIntervals]
  · unfold DecreasingIntervals IncreasingIntervals
    rw[range_snoc i hi,List.filter_append,List.map_append]
    by_cases ht:Znth i b 0<Znth i a 0
    · simp only[ht,decide_true,List.filter_cons_of_pos,List.filter_nil,List.map_cons,List.map_nil,if_true,hdec,DecreasingIntervals,IncreasingIntervals]
    · simp only[ht,decide_false,List.filter_cons,Bool.false_eq_true,if_false,List.filter_nil,List.map_nil,List.append_nil,if_false,hdec,DecreasingIntervals,IncreasingIntervals]
  · unfold PairDistancePrefix
    rw[range_snoc i hi,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
    rw[hbase];rfl
theorem bounded_snoc (xs:List (Int×Int)) (x y:Int) (hb:SegmentsBounded xs)
    (hx:1≤x ∧ x<y ∧ y≤1000000000):SegmentsBounded (xs++[(x,y)]):=by
  induction hb with
  | nil=>exact .cons hx .nil
  | cons hy ht ih=>exact .cons hy ih

theorem increasing_mem (a b:List Int) (n:Int) (s:Int×Int):s∈IncreasingIntervals a b n ↔
    ∃i,0≤i ∧ i<n ∧ Znth i a 0<Znth i b 0 ∧ s=(Znth i a 0,Znth i b 0):=by
  simp only[IncreasingIntervals,List.mem_map,List.mem_filter,decide_eq_true_eq,←SumLib.In_Zrange]
  constructor
  · rintro ⟨i,⟨⟨h0,hn⟩,hlt⟩,he⟩;exact ⟨i,h0,hn,hlt,he.symm⟩
  · rintro ⟨i,h0,hn,hlt,he⟩;exact ⟨i,⟨⟨h0,hn⟩,hlt⟩,he.symm⟩
theorem sum_single (xs:List Int) (i v:Int) (hnd:xs.Nodup):
    (xs.map (fun k=>if k=i then v else 0)).sum=if i∈xs then v else 0:=by
  induction xs with
  | nil=>simp only[List.map_nil,List.sum_nil,List.not_mem_nil,if_false]
  | cons x xs ih=>
    obtain ⟨hx,hnd⟩:=List.nodup_cons.mp hnd
    rw[List.map_cons,List.sum_cons,ih hnd]
    by_cases he:x=i
    · subst x
      simp only[if_pos rfl,if_neg hx,List.mem_cons,eq_self_iff_true,true_or,if_true,Int.add_zero]
    · by_cases hi:i∈xs
      · simp only[if_neg he,if_pos hi,List.mem_cons,hi,or_true,if_true,Int.zero_add]
      · have hh:i≠x:=Ne.symm he
        simp only[if_neg he,if_neg hi,List.mem_cons,hh,hi,false_or,if_false,Int.add_zero]
theorem map_sum_add (xs:List Int) (f g:Int→Int):
    (xs.map (fun k=>f k+g k)).sum=(xs.map f).sum+(xs.map g).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];omega
theorem map_sum_sub (xs:List Int) (f g:Int→Int):
    (xs.map (fun k=>f k-g k)).sum=(xs.map f).sum-(xs.map g).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];omega
theorem sum_two_changes (xs:List Int) (f g:Int→Int) (i j:Int) (hnd:xs.Nodup)
    (hij:i≠j) (hi:i∈xs) (hj:j∈xs) (he:∀k,k∈xs→k≠i→k≠j→f k=g k):
    (xs.map f).sum-(xs.map g).sum=(f i-g i)+(f j-g j):=by
  have hpoint:∀k,k∈xs→f k-g k=(if k=i then f i-g i else 0)+(if k=j then f j-g j else 0):=by
    intro k hk
    by_cases hki:k=i
    · subst k;simp only[if_pos rfl,if_true,if_neg hij,Int.add_zero]
    · by_cases hkj:k=j
      · subst k;simp only[if_neg (Ne.symm hij),if_pos rfl,if_true,Int.zero_add]
      · rw[he k hk hki hkj];simp only[if_neg hki,if_neg hkj];omega
  have hex:(xs.map (fun k=>f k-g k)).sum=
      (xs.map (fun k=>(if k=i then f i-g i else 0)+(if k=j then f j-g j else 0))).sum:=by
    congr 1;exact List.map_congr_left hpoint
  rw[map_sum_sub] at hex
  rw[map_sum_add,sum_single xs i _ hnd,sum_single xs j _ hnd,if_pos hi,if_pos hj] at hex
  exact hex
theorem swap_difference (a b:List Int) (i j:Int) (hlen:Zlength b=Zlength a)
    (hi:0≤i ∧ i<Zlength a) (hj:0≤j ∧ j<Zlength a):
    PairDistanceSum a b-PairDistanceSum a (replace_Znth j (Znth i b 0) (replace_Znth i (Znth j b 0) b))=
    (|Znth i a 0-Znth i b 0|-|Znth i a 0-Znth j b 0|)+(|Znth j a 0-Znth j b 0|-|Znth j a 0-Znth i b 0|):=by
  by_cases hij:i=j
  · subst j
    rw[replace_Znth_Znth i b 0,replace_Znth_Znth i b 0]
    omega
  · have hlen':Zlength (replace_Znth i (Znth j b 0) b)=Zlength b:=Zlength_replace_Znth _ _ _
    have hii:Znth i (replace_Znth j (Znth i b 0) (replace_Znth i (Znth j b 0) b)) 0=Znth j b 0:=by
      rw[Znth_replace_Znth_Diff 0 _ j i (Znth i b 0) (by omega) (by omega) (Ne.symm hij),
        Znth_replace_Znth_Same 0 b i (Znth j b 0) (by omega)]
    have hjj:Znth j (replace_Znth j (Znth i b 0) (replace_Znth i (Znth j b 0) b)) 0=Znth i b 0:=
      Znth_replace_Znth_Same 0 _ j _ (by omega)
    have hh:=sum_two_changes (SumLib.Zrange 0 (Zlength a))
      (fun k=>|Znth k a 0-Znth k b 0|)
      (fun k=>|Znth k a 0-Znth k (replace_Znth j (Znth i b 0) (replace_Znth i (Znth j b 0) b)) 0|)
      i j (SumLib.NoDup_Zrange _ _) hij ((SumLib.In_Zrange _ _ _).mp hi) ((SumLib.In_Zrange _ _ _).mp hj)
      (by
        intro k hk hki hkj
        have hk':=(SumLib.In_Zrange _ _ _).mpr hk
        dsimp only
        rw[Znth_replace_Znth_Diff 0 _ j k (Znth i b 0) (by omega) (by omega) (Ne.symm hkj),
          Znth_replace_Znth_Diff 0 b i k (Znth j b 0) (by omega) (by omega) (Ne.symm hki)])
    simpa only[PairDistanceSum,PairDistancePrefix,hii,hjj] using hh
theorem local_opposite (ai bi aj bj:Int) (hi:ai<bi) (hj:bj<aj):
    |ai-bi|+|aj-bj|-(|ai-bj|+|aj-bi|)≤2*IntervalOverlap (ai,bi) (bj,aj):=by
  unfold IntervalOverlap
  simp only[Prod.fst,Prod.snd,abs_eq_max_neg]
  omega
theorem local_opposite_positive (ai bi aj bj:Int) (hi:ai<bi) (hj:bj<aj)
    (hp:0<IntervalOverlap (ai,bi) (bj,aj)):
    |ai-bi|+|aj-bj|-(|ai-bj|+|aj-bi|)=2*IntervalOverlap (ai,bi) (bj,aj):=by
  unfold IntervalOverlap at hp ⊢
  simp only[Prod.fst,Prod.snd,abs_eq_max_neg] at hp ⊢
  omega
theorem local_nonopposite (ai bi aj bj:Int) (h1:¬(ai<bi ∧ bj<aj)) (h2:¬(aj<bj ∧ bi<ai)):
    |ai-bi|+|aj-bj|-(|ai-bj|+|aj-bi|)≤0:=by
  simp only[abs_eq_max_neg];omega
theorem swapping_bound (a b:List Int) (best:Int) (hm:SwappingOverlapMaximum a b best):
    0≤best ∧ SwappingOverlapCandidate a b best ∧ ∀v,SwappingOverlapCandidate a b v→v≤best:=by
  obtain ⟨⟨v,hv,he⟩,hb⟩:=(maximum_iff _ _ _).mp hm
  dsimp only[id] at he hb
  exact ⟨hb 0 (Or.inl rfl),he ▸ hv,hb⟩
theorem swap_improvement (a b:List Int) (best i j:Int) (hlen:Zlength b=Zlength a)
    (hm:SwappingOverlapMaximum a b best) (hi:0≤i ∧ i<Zlength a) (hj:0≤j ∧ j<Zlength a):
    PairDistanceSum a b-PairDistanceSum a (replace_Znth j (Znth i b 0) (replace_Znth i (Znth j b 0) b))≤2*best:=by
  rw[swap_difference a b i j hlen hi hj]
  have hbest:=swapping_bound a b best hm
  by_cases h1:Znth i a 0<Znth i b 0 ∧ Znth j b 0<Znth j a 0
  · have hc:SwappingOverlapCandidate a b (IntervalOverlap (Znth i a 0,Znth i b 0) (Znth j b 0,Znth j a 0)):=by
      exact Or.inr ⟨_,_,(increasing_mem a b _ _).mpr ⟨i,hi.1,hi.2,h1.1,rfl⟩,
        (increasing_mem b a _ _).mpr ⟨j,hj.1,hj.2,h1.2,rfl⟩,rfl⟩
    have hh:=hbest.2.2 _ hc
    have hl:=local_opposite _ _ _ _ h1.1 h1.2
    omega
  · by_cases h2:Znth j a 0<Znth j b 0 ∧ Znth i b 0<Znth i a 0
    · have hc:SwappingOverlapCandidate a b (IntervalOverlap (Znth j a 0,Znth j b 0) (Znth i b 0,Znth i a 0)):=by
        exact Or.inr ⟨_,_,(increasing_mem a b _ _).mpr ⟨j,hj.1,hj.2,h2.1,rfl⟩,
          (increasing_mem b a _ _).mpr ⟨i,hi.1,hi.2,h2.2,rfl⟩,rfl⟩
      have hh:=hbest.2.2 _ hc
      have hl:=local_opposite _ _ _ _ h2.1 h2.2
      omega
    · have hh:=local_nonopposite _ _ _ _ h1 h2
      omega
theorem final_spec (a b:List Int) (base best:Int) (hlen:Zlength b=Zlength a)
    (hbase:base=PairDistanceSum a b) (hm:SwappingOverlapMaximum a b best):Spec a b (base-2*best):=by
  have hb:=swapping_bound a b best hm
  have lower:∀after,AtMostOneSwap b after→base-2*best≤PairDistanceSum a after:=by
    intro after hs
    rcases hs with he|⟨i,j,hi,hin,hj,hjn,he⟩
    · subst after;omega
    · subst after
      have hh:=swap_improvement a b best i j hlen hm (by omega) (by omega)
      omega
  by_cases hz:best=0
  · refine ⟨b,⟨Or.inl rfl,?_⟩,?_⟩
    · intro after hs;have hh:=lower after hs;omega
    · omega
  · obtain ⟨s,t,hs,ht,he⟩:=hb.2.1.resolve_left hz
    obtain ⟨i,hi,hin,ha,hse⟩:=(increasing_mem a b _ s).mp hs
    obtain ⟨j,hj,hjn,hb',hte⟩:=(increasing_mem b a _ t).mp ht
    subst s;subst t
    have hlocal:=local_opposite_positive _ _ _ _ ha hb' (by omega)
    have hdiff:=swap_difference a b i j hlen ⟨hi,hin⟩ ⟨hj,hjn⟩
    let swapped:=replace_Znth j (Znth i b 0) (replace_Znth i (Znth j b 0) b)
    have hval:PairDistanceSum a swapped=base-2*best:=by dsimp only[swapped];omega
    refine ⟨swapped,⟨Or.inr ⟨i,j,hi,by omega,hj,by omega,rfl⟩,?_⟩,hval⟩
    intro after hs;rw[hval];exact lower after hs

theorem segment_shift (base k i:Int) (s:Int×Int):
    store_segment (base+k*sizeof(struct "anonymous struct 1")) (i-k) s=store_segment base i s:=by
  unfold store_segment
  have he:base+k*sizeof(struct "anonymous struct 1")+(i-k)*sizeof(struct "anonymous struct 1")=
      base+i*sizeof(struct "anonymous struct 1"):=by ring
  rw[he]
theorem rec_rebase (base k lo hi:Int) (xs:List (Int×Int)):
    naive_C_Rules.logic_equiv (naive_C_Rules.store_array_rec store_segment base lo hi xs)
      (naive_C_Rules.store_array_rec store_segment (base+k*sizeof(struct "anonymous struct 1")) (lo-k) (hi-k) xs):=by
  induction xs generalizing lo with
  | nil=>
    constructor <;> intro st hh
    · exact ⟨by change lo-k=hi-k;have he:lo=hi:=hh.1;omega,hh.2⟩
    · exact ⟨by change lo=hi;have he:lo-k=hi-k:=hh.1;omega,hh.2⟩
  | cons x xs ih=>
    change naive_C_Rules.logic_equiv
      (store_segment base lo x ** naive_C_Rules.store_array_rec store_segment base (lo+1) hi xs)
      (store_segment (base+k*sizeof(struct "anonymous struct 1")) (lo-k) x **
        naive_C_Rules.store_array_rec store_segment (base+k*sizeof(struct "anonymous struct 1")) (lo-k+1) (hi-k) xs)
    rw[segment_shift,show lo-k+1=(lo+1)-k from by omega]
    exact ⟨naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hh=>hh) (ih (lo+1)).1,
      naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hh=>hh) (ih (lo+1)).2⟩
theorem rec_append (base lo mid hi:Int) (xs ys:List (Int×Int)) (hlen:Zlength xs=mid-lo):
    naive_C_Rules.logic_equiv (naive_C_Rules.store_array_rec store_segment base lo hi (xs++ys))
      (naive_C_Rules.store_array_rec store_segment base lo mid xs ** naive_C_Rules.store_array_rec store_segment base mid hi ys):=by
  induction xs generalizing lo with
  | nil=>
    have he:mid=lo:=by change 0=mid-lo at hlen;omega
    subst mid
    change naive_C_Rules.logic_equiv (naive_C_Rules.store_array_rec store_segment base lo hi ys)
      ((“lo=lo” && “([]:List (Int×Int))=[]” && emp) ** naive_C_Rules.store_array_rec store_segment base lo hi ys)
    constructor <;> entailer!
  | cons x xs ih=>
    have hl:Zlength xs=mid-(lo+1):=by simp only[Zlength_cons] at hlen;omega
    change naive_C_Rules.logic_equiv
      (store_segment base lo x ** naive_C_Rules.store_array_rec store_segment base (lo+1) hi (xs++ys))
      ((store_segment base lo x ** naive_C_Rules.store_array_rec store_segment base (lo+1) mid xs) **
        naive_C_Rules.store_array_rec store_segment base mid hi ys)
    constructor
    · change (store_segment base lo x ** naive_C_Rules.store_array_rec store_segment base (lo+1) hi (xs++ys)) |--
        ((store_segment base lo x ** naive_C_Rules.store_array_rec store_segment base (lo+1) mid xs) ** naive_C_Rules.store_array_rec store_segment base mid hi ys)
      have hh:=ih (lo+1) hl
      sep_apply hh.1
      cancel
    · have hh:=ih (lo+1) hl
      sep_apply hh.2
      cancel
theorem segment_full_split (base n i:Int) (xs:List (Int×Int)) (d:Int×Int)
    (hlen:Zlength xs=n) (hi:0≤i ∧ i<n):
    SegArray.full base n xs |--
      SegArray.full base i (sublist 0 i xs) ** store_segment base i (Znth i xs d) **
      SegArray.full (base+(i+1)*sizeof(struct "anonymous struct 1")) (n-i-1) (sublist (i+1) n xs):=by
  have hl:Zlength (sublist 0 i xs)=i:=by
    have hh:Zlength (sublist 0 i xs)=i-0:=ListLib.Zlength_sublist 0 i xs (by omega) (show i≤Zlength xs from by omega)
    simpa only[Int.sub_zero] using hh
  have he:xs=sublist 0 i xs++(Znth i xs d::sublist (i+1) n xs):=by
    conv_lhs=>rw[←sublist_self xs n hlen.symm,sublist_split 0 n i xs (by omega) (by omega),
      sublist_split i n (i+1) xs (by omega) (by omega),sublist_single d i xs (by omega)]
    rfl
  unfold SegArray.full SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array
  conv_lhs=>rw[he]
  sep_apply (rec_append base 0 i n (sublist 0 i xs) (Znth i xs d::sublist (i+1) n xs) (by simpa only[Int.sub_zero] using hl)).1
  change naive_C_Rules.store_array_rec store_segment base 0 i (sublist 0 i xs) **
    (store_segment base i (Znth i xs d) ** naive_C_Rules.store_array_rec store_segment base (i+1) n (sublist (i+1) n xs)) |-- _
  sep_apply (rec_rebase base (i+1) (i+1) n (sublist (i+1) n xs)).1
  simp only[Int.sub_self,show n-(i+1)=n-i-1 from by omega]
  cancel
theorem segment_full_merge (base n i:Int) (xs:List (Int×Int)) (d:Int×Int)
    (hlen:Zlength xs=n) (hi:0≤i ∧ i<n):
    SegArray.full base i (sublist 0 i xs) ** store_segment base i (Znth i xs d) **
      SegArray.full (base+(i+1)*sizeof(struct "anonymous struct 1")) (n-i-1) (sublist (i+1) n xs)
      |-- SegArray.full base n xs:=by
  have hl:Zlength (sublist 0 i xs)=i:=by
    have hh:Zlength (sublist 0 i xs)=i-0:=ListLib.Zlength_sublist 0 i xs (by omega) (show i≤Zlength xs from by omega)
    simpa only[Int.sub_zero] using hh
  have he:xs=sublist 0 i xs++(Znth i xs d::sublist (i+1) n xs):=by
    conv_lhs=>rw[←sublist_self xs n hlen.symm,sublist_split 0 n i xs (by omega) (by omega),
      sublist_split i n (i+1) xs (by omega) (by omega),sublist_single d i xs (by omega)]
    rfl
  unfold SegArray.full SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array
  have hrebase:naive_C_Rules.store_array_rec store_segment (base+(i+1)*sizeof(struct "anonymous struct 1")) 0 (n-i-1) (sublist (i+1) n xs)
      |-- naive_C_Rules.store_array_rec store_segment base (i+1) n (sublist (i+1) n xs):=by
    simpa only[Int.sub_self,show n-(i+1)=n-i-1 from by omega] using (rec_rebase base (i+1) (i+1) n (sublist (i+1) n xs)).2
  sep_apply hrebase
  conv_rhs=>rw[he]
  have hh:naive_C_Rules.store_array_rec store_segment base 0 i (sublist 0 i xs) **
      (store_segment base i (Znth i xs d) ** naive_C_Rules.store_array_rec store_segment base (i+1) n (sublist (i+1) n xs)) |--
      naive_C_Rules.store_array_rec store_segment base 0 n (sublist 0 i xs++(Znth i xs d::sublist (i+1) n xs)):=
    (rec_append base 0 i n (sublist 0 i xs) (Znth i xs d::sublist (i+1) n xs) (by simpa only[Int.sub_zero] using hl)).2
  sep_apply hh
  cancel
theorem segment_snoc (base n:Int) (xs:List (Int×Int)) (x:Int×Int) (hlen:Zlength xs=n):
    SegArray.full base n xs ** store_segment base n x |-- SegArray.full base (n+1) (xs++[x]):=by
  have hone:store_segment base n x |-- naive_C_Rules.store_array_rec store_segment base n (n+1) [x]:=by
    change store_segment base n x |-- store_segment base n x ** (“n+1=n+1” && “([]:List (Int×Int))=[]” && emp)
    entailer!
  unfold SegArray.full SimpleC.SL.SeparationLogic.AggregateRules.store_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_array
  sep_apply hone
  sep_apply (rec_append base 0 n (n+1) xs [x] (by simpa only[Int.sub_zero] using hlen)).2
  cancel

theorem undef_segment_shift (base k i:Int):
    undef_segment (base+k*sizeof(struct "anonymous struct 1")) (i-k)=undef_segment base i:=by
  unfold undef_segment
  have he:base+k*sizeof(struct "anonymous struct 1")+(i-k)*sizeof(struct "anonymous struct 1")=
      base+i*sizeof(struct "anonymous struct 1"):=by ring
  rw[he]
theorem undef_rec_rebase (base k lo hi:Int) (count:Nat):
    naive_C_Rules.logic_equiv (naive_C_Rules.store_undef_array_rec undef_segment base lo hi count)
      (naive_C_Rules.store_undef_array_rec undef_segment (base+k*sizeof(struct "anonymous struct 1")) (lo-k) (hi-k) count):=by
  induction count generalizing lo with
  | zero=>
    constructor <;> intro st hh
    · exact ⟨by change lo-k=hi-k;have he:lo=hi:=hh.1;omega,hh.2⟩
    · exact ⟨by change lo=hi;have he:lo-k=hi-k:=hh.1;omega,hh.2⟩
  | succ count ih=>
    change naive_C_Rules.logic_equiv
      (undef_segment base lo ** naive_C_Rules.store_undef_array_rec undef_segment base (lo+1) hi count)
      (undef_segment (base+k*sizeof(struct "anonymous struct 1")) (lo-k) **
        naive_C_Rules.store_undef_array_rec undef_segment (base+k*sizeof(struct "anonymous struct 1")) (lo-k+1) (hi-k) count)
    rw[undef_segment_shift,show lo-k+1=(lo+1)-k from by omega]
    exact ⟨naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hh=>hh) (ih (lo+1)).1,
      naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hh=>hh) (ih (lo+1)).2⟩
theorem undef_full_head (base n:Int) (hn:0<n):SegArray.undef_full base n |--
    undef_segment base 0 ** SegArray.undef_full (base+sizeof(struct "anonymous struct 1")) (n-1):=by
  unfold SegArray.undef_full SimpleC.SL.SeparationLogic.AggregateRules.store_undef_array SimpleC.SL.CommonAssertion.DerivedPredSig.store_undef_array
  have he:n.toNat=(n-1).toNat+1:=by omega
  conv_lhs=>rw[he]
  change undef_segment base 0 ** naive_C_Rules.store_undef_array_rec undef_segment base 1 n (n-1).toNat |-- _
  have hh:= (undef_rec_rebase base 1 1 n (n-1).toNat).1
  simp only[Int.one_mul,Int.sub_self] at hh
  exact naive_C_Rules.toContext.derivable1_sepcon_mono _ _ _ _ (fun _ hh=>hh) hh
theorem segment_empty (base:Int):naive_C_Rules.logic_equiv (SegArray.full base 0 []) emp:=by
  constructor <;> intro st hh
  · exact hh.2.2
  · exact ⟨rfl,rfl,hh⟩
theorem undef_segment_empty (base:Int):naive_C_Rules.logic_equiv (SegArray.undef_full base 0) emp:=by
  constructor <;> intro st hh
  · exact hh.2
  · exact ⟨rfl,hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P087_1513F_swapping_problem_lib
