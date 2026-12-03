import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import MaxMinLib.Interface
import SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib
open AUXLib MaxMinLib
namespace LIS
export SimpleC.EE.LLM_bench.Algorithms.longest_increasing_subsequence.longest_increasing_subsequence_lib
  (StrictlyIncreasingValues ValidIncreasingSubsequence ValidIncreasingSubsequenceEndingAt LISEndingAtLength
   valid_single valid_extend valid_split snoc_length snoc_old snoc_last max_id)
end LIS

def ChoirStrictlyIncreasingValues (heights indices:List Int):Prop:=∀p q,
  0 ≤ p ∧ p < q ∧ q < Zlength indices → Znth (Znth p indices 0) heights 0 < Znth (Znth q indices 0) heights 0

def ChoirStrictlyDecreasingValues (heights indices:List Int):Prop:=∀p q,
  0 ≤ p ∧ p < q ∧ q < Zlength indices → Znth (Znth q indices 0) heights 0 < Znth (Znth p indices 0) heights 0

def ChoirValidIncreasingEndingAt (heights:List Int) (peak:Int) (indices:List Int):Prop:=
  (0 ≤ peak ∧ peak < Zlength heights) ∧ Forall (fun idx=>0 ≤ idx ∧ idx ≤ peak) indices ∧
  mono_inc indices ∧ ChoirStrictlyIncreasingValues heights indices ∧ ∃pre,indices=pre++[peak]

def ChoirValidDecreasingStartingAt (heights:List Int) (peak:Int) (indices:List Int):Prop:=
  (0 ≤ peak ∧ peak < Zlength heights) ∧ Forall (fun idx=>peak ≤ idx ∧ idx < Zlength heights) indices ∧
  mono_inc indices ∧ ChoirStrictlyDecreasingValues heights indices ∧ ∃tail,indices=peak::tail

def ChoirLeftLength (heights:List Int) (peak answer:Int):Prop:=
  max_value_of_subset (· ≤ ·) (ChoirValidIncreasingEndingAt heights peak) Zlength answer

def ChoirRightLength (heights:List Int) (peak answer:Int):Prop:=
  max_value_of_subset (· ≤ ·) (ChoirValidDecreasingStartingAt heights peak) Zlength answer

def ChoirDPLeftPrefix (heights dp:List Int) (hi:Int):Prop:=
  (∀k,0 ≤ k ∧ k < hi → ChoirLeftLength heights k (Znth k dp 0)) ∧ Forall (Eq 1) (sublist hi (Zlength heights) dp)

def ChoirLeftCandidate (heights dp:List Int) (peak scanned candidate:Int):Prop:=candidate=1 ∨
  ∃k,(scanned ≤ k ∧ k < peak) ∧ Znth k heights 0 < Znth peak heights 0 ∧ candidate=Znth k dp 0+1

def ChoirLeftInnerProgress (heights dp:List Int) (peak scanned:Int):Prop:=
  (∀k,0 ≤ k ∧ k < peak → ChoirLeftLength heights k (Znth k dp 0)) ∧
  Forall (Eq 1) (sublist (peak+1) (Zlength heights) dp) ∧
  max_value_of_subset (· ≤ ·) (ChoirLeftCandidate heights dp peak scanned) id (Znth peak dp 0)

def ChoirDPRightSuffix (heights dp:List Int) (lo:Int):Prop:=
  (∀k,lo ≤ k ∧ k < Zlength heights → ChoirRightLength heights k (Znth k dp 0)) ∧ Forall (Eq 1) (sublist 0 lo dp)

def ChoirRightCandidate (heights dp:List Int) (peak scanned candidate:Int):Prop:=candidate=1 ∨
  ∃k,(peak < k ∧ k < scanned) ∧ Znth k heights 0 < Znth peak heights 0 ∧ candidate=Znth k dp 0+1

def ChoirRightInnerProgress (heights dp:List Int) (peak scanned:Int):Prop:=
  (∀k,peak < k ∧ k < Zlength heights → ChoirRightLength heights k (Znth k dp 0)) ∧
  Forall (Eq 1) (sublist 0 peak dp) ∧
  max_value_of_subset (· ≤ ·) (ChoirRightCandidate heights dp peak scanned) id (Znth peak dp 0)

def ChoirPeakLength (heights:List Int) (peak answer:Int):Prop:=∃left right,
  ChoirLeftLength heights peak left ∧ ChoirRightLength heights peak right ∧ answer=left+right-1

def ChoirBestPrefix (heights:List Int) (limit answer:Int):Prop:=
  (limit=0 ∧ answer=0) ∨ (0 < limit ∧ max_value_of_subset (· ≤ ·)
    (fun candidate=>∃peak,(0 ≤ peak ∧ peak < limit) ∧ ChoirPeakLength heights peak candidate) id answer)

def ChoirMinimumRemovals (heights:List Int) (removed:Int):Prop:=min_value_of_subset (· ≤ ·)
  (fun arms:List Int×List Int=>∃peak,ChoirValidIncreasingEndingAt heights peak arms.1 ∧ ChoirValidDecreasingStartingAt heights peak arms.2)
  (fun arms=>Zlength heights-(Zlength arms.1+Zlength arms.2-1)) removed

theorem left_valid_iff (a:List Int) (i:Int) (xs:List Int):ChoirValidIncreasingEndingAt a i xs ↔
    LIS.ValidIncreasingSubsequenceEndingAt a i xs := by
  constructor
  · rintro ⟨hi,hb,hm,hv,he⟩
    refine ⟨hi,⟨by omega,by omega,?_,hm,hv⟩,he⟩
    exact Forall.iff_forall_mem.mpr (fun x hx=>by have hh:=hb.mem hx;omega)
  · rintro ⟨hi,hv,he⟩
    refine ⟨hi,?_,hv.2.2.2.1,hv.2.2.2.2,he⟩
    exact Forall.iff_forall_mem.mpr (fun x hx=>by have hh:=hv.2.2.1.mem hx;omega)

theorem left_single (a:List Int) (i:Int) (hi:0 ≤ i ∧ i < Zlength a):ChoirValidIncreasingEndingAt a i [i]:=
  (left_valid_iff a i [i]).mpr (LIS.valid_single a i hi)

theorem left_extend (a xs:List Int) (k i:Int) (hx:ChoirValidIncreasingEndingAt a k xs)
    (hi:0 ≤ i ∧ i < Zlength a) (hki:k < i) (hv:Znth k a 0 < Znth i a 0):
    ChoirValidIncreasingEndingAt a i (xs++[i]):=
  (left_valid_iff a i _).mpr (LIS.valid_extend a xs k i ((left_valid_iff a k xs).mp hx) hi hki hv)

theorem left_split (a xs:List Int) (i:Int) (hx:ChoirValidIncreasingEndingAt a i xs):
    xs=[i] ∨ ∃ys k,xs=ys++[i] ∧ ChoirValidIncreasingEndingAt a k ys ∧ k < i ∧ Znth k a 0 < Znth i a 0 := by
  rcases LIS.valid_split a xs i ((left_valid_iff a i xs).mp hx) with he|⟨ys,k,he,hk,hki,hv⟩
  · exact Or.inl he
  · exact Or.inr ⟨ys,k,he,(left_valid_iff a k ys).mpr hk,hki,hv⟩

theorem indices_length_bound (xs:List Int) (lo hi:Int) (hr:lo ≤ hi) (hm:mono_inc xs)
    (hb:Forall (fun x=>lo ≤ x ∧ x < hi) xs):Zlength xs ≤ hi-lo := by
  induction xs generalizing lo with
  | nil=>change (0:Int) ≤ hi-lo;omega
  | cons x xs ih=>
    obtain ⟨hhead,htail⟩:=(mono_inc_cons x xs).mp hm
    have hx:=hb.mem List.mem_cons_self
    have hxs:Forall (fun y=>x+1 ≤ y ∧ y < hi) xs:=by
      apply Forall.iff_forall_mem.mpr
      intro y hy;have hh:=hb.mem (List.mem_cons_of_mem x hy);have hlt:=hhead.mem hy;omega
    have hh:=ih (x+1) (by omega) htail hxs
    rw[Zlength_cons];omega

theorem left_bounds (a:List Int) (i v:Int) (h:ChoirLeftLength a i v):1 ≤ v ∧ v ≤ i+1 := by
  obtain ⟨xs,⟨hx,hu⟩,he⟩:=h
  have hlen:=indices_length_bound xs 0 (i+1) (by have hh:=hx.1;omega) hx.2.2.1
    (Forall.iff_forall_mem.mpr (fun x hmem=>by have hh:=hx.2.1.mem hmem;omega))
  obtain ⟨pre,hpre⟩:=hx.2.2.2.2
  have hn:=Zlength_nonneg pre
  rw[hpre,LIS.snoc_length] at he hlen
  omega

theorem right_single (a:List Int) (i:Int) (hi:0 ≤ i ∧ i < Zlength a):ChoirValidDecreasingStartingAt a i [i] := by
  refine ⟨hi,Forall.cons ⟨le_refl _,hi.2⟩ Forall.nil,mono_inc_single i,?_,[],rfl⟩
  intro p q hp;change 0 ≤ p ∧ p < q ∧ q < (1:Int) at hp;omega

theorem right_extend (a xs:List Int) (k i:Int) (hx:ChoirValidDecreasingStartingAt a k xs)
    (hi:0 ≤ i ∧ i < Zlength a) (hik:i < k) (hv:Znth k a 0 < Znth i a 0):
    ChoirValidDecreasingStartingAt a i (i::xs) := by
  obtain ⟨hk,hb,hm,hdec,tail,he⟩:=hx
  have hxn:0 < Zlength xs:=by rw[he,Zlength_cons];have hh:=Zlength_nonneg tail;omega
  have hhead:Znth 0 xs 0=k:=by rw[he,Znth0_cons]
  refine ⟨hi,?_,?_,?_,xs,rfl⟩
  · apply Forall.cons ⟨le_refl _,hi.2⟩
    exact Forall.iff_forall_mem.mpr (fun x hmem=>by have hh:=hb.mem hmem;omega)
  · apply (mono_inc_cons i xs).mpr
    exact ⟨Forall.iff_forall_mem.mpr (fun x hmem=>by have hh:=hb.mem hmem;omega),hm⟩
  · intro p q hp
    rw[Znth_cons 0 q i xs (by omega)]
    by_cases hp0:p=0
    · rw[hp0,Znth0_cons]
      by_cases hq1:q=1
      · rw[hq1,show (1:Int)-1=0 by omega,hhead];exact hv
      · have hlt:=hdec 0 (q-1) (by rw[Zlength_cons] at hp;omega)
        rw[hhead] at hlt;omega
    · rw[Znth_cons 0 p i xs (by omega)]
      exact hdec (p-1) (q-1) (by rw[Zlength_cons] at hp;omega)

theorem right_split (a xs:List Int) (i:Int) (hx:ChoirValidDecreasingStartingAt a i xs):
    xs=[i] ∨ ∃ys k,xs=i::ys ∧ ChoirValidDecreasingStartingAt a k ys ∧ i < k ∧ Znth k a 0 < Znth i a 0 := by
  obtain ⟨hi,hb,hm,hv,tail,rfl⟩:=hx
  cases tail with
  | nil=>exact Or.inl rfl
  | cons k ks=>
    have hlen:Zlength (i::k::ks)=Zlength ks+2:=by rw[Zlength_cons,Zlength_cons];omega
    have hnon:=Zlength_nonneg ks
    have hik:=hm 0 1 (by omega) (by omega) (by omega)
    have hval:=hv 0 1 (by omega)
    change i < k at hik
    change Znth k a 0 < Znth i a 0 at hval
    have hk:=hb.mem (List.mem_cons_of_mem i List.mem_cons_self)
    have hmtail:=((mono_inc_cons i (k::ks)).mp hm).2
    refine Or.inr ⟨k::ks,k,rfl,⟨⟨by omega,hk.2⟩,?_,hmtail,?_,ks,rfl⟩,hik,hval⟩
    · apply Forall.iff_forall_mem.mpr
      intro x hmem
      have hh:=hb.mem (List.mem_cons_of_mem i hmem)
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact ⟨le_refl _,hh.2⟩
      · have hx':=((mono_inc_cons k ks).mp hmtail).1.mem hmem;omega
    · intro p q hp
      have hval':=hv (p+1) (q+1) (by rw[Zlength_cons];omega)
      rw[Znth_cons 0 (p+1) i (k::ks) (by omega),Znth_cons 0 (q+1) i (k::ks) (by omega)] at hval'
      simpa only[Int.add_sub_cancel] using hval'

theorem right_bounds (a:List Int) (i v:Int) (h:ChoirRightLength a i v):1 ≤ v ∧ v ≤ Zlength a-i := by
  obtain ⟨xs,⟨hx,hu⟩,he⟩:=h
  have hlen:=indices_length_bound xs i (Zlength a) (by have hh:=hx.1;omega) hx.2.2.1 hx.2.1
  obtain ⟨tail,htail⟩:=hx.2.2.2.2
  have hn:=Zlength_nonneg tail
  rw[htail,Zlength_cons] at he hlen
  omega



theorem ones_view (xs:List Int) (lo hi:Int) (hb:0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Zlength xs):
    Forall (Eq 1) (sublist lo hi xs) ↔ ∀k,lo ≤ k ∧ k < hi → Znth k xs 0=1 := by
  have hlen:Zlength (sublist lo hi xs)=hi-lo:=ListLib.Zlength_sublist lo hi xs ⟨hb.1,hb.2.1⟩ hb.2.2
  rw[Forall_Znth (Eq 1) 0 (sublist lo hi xs)]
  constructor
  · intro h k hk
    have hh:=h (k-lo) (by rw[hlen];omega)
    have he:Znth (k-lo) (sublist lo hi xs) 0=Znth k xs 0:=by
      have ht:=ListLib.Znth_sublist 0 lo (k-lo) hi xs hb.1 (by omega)
      simpa only[Int.sub_add_cancel] using ht
    rw[he] at hh;exact hh.symm
  · intro h k hk
    rw[hlen] at hk
    have he:Znth k (sublist lo hi xs) 0=Znth (k+lo) xs 0:=ListLib.Znth_sublist 0 lo k hi xs hb.1 hk
    rw[he];exact (h (k+lo) (by omega)).symm

theorem ones_replace_outside (xs:List Int) (lo hi i v:Int)
    (hb:0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Zlength xs) (hi':0 ≤ i ∧ i < Zlength xs)
    (hout:i < lo ∨ hi ≤ i) (h:Forall (Eq 1) (sublist lo hi xs)):
    Forall (Eq 1) (sublist lo hi (replace_Znth i v xs)) := by
  apply (ones_view _ lo hi (by rw[Zlength_replace_Znth];exact hb)).mpr
  intro k hk
  rw[Znth_replace_Znth_Diff 0 xs i k v hi' (by omega) (by rcases hout with hlt|hge <;> omega)]
  exact (ones_view xs lo hi hb).mp h k hk

theorem left_candidate_step (a dp:List Int) (p j c:Int) (hj:j < p):
    ChoirLeftCandidate a dp p j c ↔ ChoirLeftCandidate a dp p (j+1) c ∨
      (Znth j a 0 < Znth p a 0 ∧ c=Znth j dp 0+1) := by
  constructor
  · rintro (he|⟨k,hk,hv,he⟩)
    · exact Or.inl (Or.inl he)
    · by_cases hkj:k=j
      · subst k;exact Or.inr ⟨hv,he⟩
      · exact Or.inl (Or.inr ⟨k,by omega,hv,he⟩)
  · rintro ((he|⟨k,hk,hv,he⟩)|⟨hv,he⟩)
    · exact Or.inl he
    · exact Or.inr ⟨k,by omega,hv,he⟩
    · exact Or.inr ⟨j,⟨le_refl _,hj⟩,hv,he⟩

theorem right_candidate_step (a dp:List Int) (p j c:Int) (hj:p < j):
    ChoirRightCandidate a dp p (j+1) c ↔ ChoirRightCandidate a dp p j c ∨
      (Znth j a 0 < Znth p a 0 ∧ c=Znth j dp 0+1) := by
  constructor
  · rintro (he|⟨k,hk,hv,he⟩)
    · exact Or.inl (Or.inl he)
    · by_cases hkj:k=j
      · subst k;exact Or.inr ⟨hv,he⟩
      · exact Or.inl (Or.inr ⟨k,by omega,hv,he⟩)
  · rintro ((he|⟨k,hk,hv,he⟩)|⟨hv,he⟩)
    · exact Or.inl he
    · exact Or.inr ⟨k,by omega,hv,he⟩
    · exact Or.inr ⟨j,⟨hj,by omega⟩,hv,he⟩

theorem left_candidate_replace (a dp:List Int) (p j c v:Int) (hb:0 ≤ j ∧ j ≤ p ∧ p < Zlength dp):
    ChoirLeftCandidate a (replace_Znth p v dp) p j c ↔ ChoirLeftCandidate a dp p j c := by
  constructor <;> rintro (he|⟨k,hk,hv,he⟩)
  · exact Or.inl he
  · rw[Znth_replace_Znth_Diff 0 dp p k v (by omega) (by omega) (by omega)] at he
    exact Or.inr ⟨k,hk,hv,he⟩
  · exact Or.inl he
  · refine Or.inr ⟨k,hk,hv,?_⟩
    rw[Znth_replace_Znth_Diff 0 dp p k v (by omega) (by omega) (by omega)];exact he

theorem right_candidate_replace (a dp:List Int) (p j c v:Int) (hb:0 ≤ p ∧ p < j ∧ j ≤ Zlength dp):
    ChoirRightCandidate a (replace_Znth p v dp) p j c ↔ ChoirRightCandidate a dp p j c := by
  constructor <;> rintro (he|⟨k,hk,hv,he⟩)
  · exact Or.inl he
  · rw[Znth_replace_Znth_Diff 0 dp p k v (by omega) (by omega) (by omega)] at he
    exact Or.inr ⟨k,hk,hv,he⟩
  · exact Or.inl he
  · refine Or.inr ⟨k,hk,hv,?_⟩
    rw[Znth_replace_Znth_Diff 0 dp p k v (by omega) (by omega) (by omega)];exact he

theorem max_unique {P:List Int → Prop} {u v:Int}
    (hu:max_value_of_subset (· ≤ ·) P Zlength u) (hv:max_value_of_subset (· ≤ ·) P Zlength v):u=v := by
  obtain ⟨xs,⟨hx,hxu⟩,hxe⟩:=hu
  obtain ⟨ys,⟨hy,hyu⟩,hye⟩:=hv
  have hh:=hxu ys hy;have hh':=hyu xs hx;omega

theorem left_complete (a dp:List Int) (p:Int) (hp:0 ≤ p ∧ p < Zlength a)
    (h:ChoirLeftInnerProgress a dp p 0):ChoirDPLeftPrefix a dp (p+1) := by
  obtain ⟨hd,hones,hmax⟩:=h
  have forward:∀c,ChoirLeftCandidate a dp p 0 c → ∃xs,ChoirValidIncreasingEndingAt a p xs ∧ Zlength xs=c:=by
    intro c hc
    rcases hc with rfl|⟨k,hk,hv,rfl⟩
    · exact ⟨[p],left_single a p hp,rfl⟩
    · obtain ⟨xs,⟨hx,hu⟩,he⟩:=hd k hk
      exact ⟨xs++[p],left_extend a xs k p hx hp hk.2 hv,by rw[LIS.snoc_length];omega⟩
  have backward:∀xs,ChoirValidIncreasingEndingAt a p xs → ∃c,ChoirLeftCandidate a dp p 0 c ∧ Zlength xs ≤ c:=by
    intro xs hx
    rcases left_split a xs p hx with rfl|⟨ys,k,rfl,hk,hkp,hv⟩
    · exact ⟨1,Or.inl rfl,by change (1:Int) ≤ 1;omega⟩
    · obtain ⟨best,⟨hb,hu⟩,he⟩:=hd k ⟨hk.1.1,hkp⟩
      have hh:=hu ys hk
      exact ⟨Znth k dp 0+1,Or.inr ⟨k,⟨hk.1.1,hkp⟩,hv,rfl⟩,by rw[LIS.snoc_length];omega⟩
  have hend:ChoirLeftLength a p (Znth p dp 0):=by
    obtain ⟨c,⟨hc,hu⟩,he⟩:=hmax
    obtain ⟨xs,hx,hlen⟩:=forward c hc
    refine ⟨xs,⟨hx,?_⟩,by change Zlength xs=Znth p dp 0;exact hlen.trans he⟩
    intro ys hy
    obtain ⟨v,hv,hyv⟩:=backward ys hy
    have hh:=hu v hv;change v ≤ c at hh;omega
  refine ⟨?_,hones⟩
  intro k hk
  by_cases hkp:k < p
  · exact hd k ⟨hk.1,hkp⟩
  · have he:k=p:=by omega
    exact he ▸ hend

theorem right_complete (a dp:List Int) (p:Int) (hp:0 ≤ p ∧ p < Zlength a)
    (h:ChoirRightInnerProgress a dp p (Zlength a)):ChoirDPRightSuffix a dp p := by
  obtain ⟨hd,hones,hmax⟩:=h
  have forward:∀c,ChoirRightCandidate a dp p (Zlength a) c → ∃xs,ChoirValidDecreasingStartingAt a p xs ∧ Zlength xs=c:=by
    intro c hc
    rcases hc with rfl|⟨k,hk,hv,rfl⟩
    · exact ⟨[p],right_single a p hp,rfl⟩
    · obtain ⟨xs,⟨hx,hu⟩,he⟩:=hd k hk
      exact ⟨p::xs,right_extend a xs k p hx hp hk.1 hv,by rw[Zlength_cons];omega⟩
  have backward:∀xs,ChoirValidDecreasingStartingAt a p xs → ∃c,ChoirRightCandidate a dp p (Zlength a) c ∧ Zlength xs ≤ c:=by
    intro xs hx
    rcases right_split a xs p hx with rfl|⟨ys,k,rfl,hk,hpk,hv⟩
    · exact ⟨1,Or.inl rfl,by change (1:Int) ≤ 1;omega⟩
    · obtain ⟨best,⟨hb,hu⟩,he⟩:=hd k ⟨hpk,hk.1.2⟩
      have hh:=hu ys hk
      exact ⟨Znth k dp 0+1,Or.inr ⟨k,⟨hpk,hk.1.2⟩,hv,rfl⟩,by rw[Zlength_cons];omega⟩
  have hend:ChoirRightLength a p (Znth p dp 0):=by
    obtain ⟨c,⟨hc,hu⟩,he⟩:=hmax
    obtain ⟨xs,hx,hlen⟩:=forward c hc
    refine ⟨xs,⟨hx,?_⟩,by change Zlength xs=Znth p dp 0;exact hlen.trans he⟩
    intro ys hy
    obtain ⟨v,hv,hyv⟩:=backward ys hy
    have hh:=hu v hv;change v ≤ c at hh;omega
  refine ⟨?_,hones⟩
  intro k hk
  by_cases hpk:p < k
  · exact hd k ⟨hpk,hk.2⟩
  · have he:k=p:=by omega
    exact he ▸ hend



theorem left_initial (a dp:List Int) (p:Int) (hp:0 ≤ p ∧ p < Zlength a) (hl:Zlength dp=Zlength a)
    (h:ChoirDPLeftPrefix a dp p):ChoirLeftInnerProgress a dp p p := by
  have hov:∀k,p ≤ k ∧ k < Zlength a → Znth k dp 0=1:=(ones_view dp p (Zlength a) (by omega)).mp h.2
  have he:=hov p (by omega)
  refine ⟨h.1,?_,LIS.max_id.mpr ⟨?_,?_⟩⟩
  · apply (ones_view dp (p+1) (Zlength a) (by omega)).mpr
    intro k hk;exact hov k (by omega)
  · exact Or.inl he
  · intro c hc
    rcases hc with rfl|⟨k,hk,_,_⟩ <;> omega

theorem right_initial (a dp:List Int) (p:Int) (hp:0 ≤ p ∧ p < Zlength a) (hl:Zlength dp=Zlength a)
    (h:ChoirDPRightSuffix a dp (p+1)):ChoirRightInnerProgress a dp p (p+1) := by
  have hov:∀k,0 ≤ k ∧ k < p+1 → Znth k dp 0=1:=(ones_view dp 0 (p+1) (by omega)).mp h.2
  have he:=hov p (by omega)
  refine ⟨?_,?_,LIS.max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk;exact h.1 k (by omega)
  · apply (ones_view dp 0 p (by omega)).mpr
    intro k hk;exact hov k (by omega)
  · exact Or.inl he
  · intro c hc
    rcases hc with rfl|⟨k,hk,_,_⟩ <;> omega


theorem left_step (a dp:List Int) (p j v:Int) (hp:0 ≤ p ∧ p < Zlength a) (hj:0 ≤ j ∧ j < p)
    (hl:Zlength dp=Zlength a) (h:ChoirLeftInnerProgress a dp p (j+1))
    (hval:v=Znth p dp 0 ∨ (Znth j a 0 < Znth p a 0 ∧ v=Znth j dp 0+1))
    (hdom:Znth p dp 0 ≤ v ∧ (Znth j a 0 < Znth p a 0 → Znth j dp 0+1 ≤ v)):
    ChoirLeftInnerProgress a (replace_Znth p v dp) p j := by
  obtain ⟨hd,hones,hmax⟩:=h
  obtain ⟨hold,hupper⟩:=LIS.max_id.mp hmax
  have hself:=Znth_replace_Znth_Same 0 dp p v (by omega)
  refine ⟨?_,ones_replace_outside dp (p+1) (Zlength a) p v (by omega) (by omega) (by omega) hones,LIS.max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk
    rw[Znth_replace_Znth_Diff 0 dp p k v (by omega) (by omega) (by omega)]
    exact hd k hk
  · rw[hself,left_candidate_replace a dp p j v v (by omega),left_candidate_step a dp p j v (by omega)]
    rcases hval with he|hh
    · rw[he];exact Or.inl hold
    · exact Or.inr hh
  · intro c hc
    rw[left_candidate_replace a dp p j c v (by omega),left_candidate_step a dp p j c (by omega)] at hc
    rw[hself]
    rcases hc with hc|⟨hv,he⟩
    · have hh:=hupper c hc;omega
    · have hh:=hdom.2 hv;omega


theorem right_step (a dp:List Int) (p j v:Int) (hp:0 ≤ p ∧ p < Zlength a) (hj:p < j ∧ j < Zlength a)
    (hl:Zlength dp=Zlength a) (h:ChoirRightInnerProgress a dp p j)
    (hval:v=Znth p dp 0 ∨ (Znth j a 0 < Znth p a 0 ∧ v=Znth j dp 0+1))
    (hdom:Znth p dp 0 ≤ v ∧ (Znth j a 0 < Znth p a 0 → Znth j dp 0+1 ≤ v)):
    ChoirRightInnerProgress a (replace_Znth p v dp) p (j+1) := by
  obtain ⟨hd,hones,hmax⟩:=h
  obtain ⟨hold,hupper⟩:=LIS.max_id.mp hmax
  have hself:=Znth_replace_Znth_Same 0 dp p v (by omega)
  refine ⟨?_,ones_replace_outside dp 0 p p v (by omega) (by omega) (by omega) hones,LIS.max_id.mpr ⟨?_,?_⟩⟩
  · intro k hk
    rw[Znth_replace_Znth_Diff 0 dp p k v (by omega) (by omega) (by omega)]
    exact hd k hk
  · rw[hself,right_candidate_replace a dp p (j+1) v v (by omega),right_candidate_step a dp p j v (by omega)]
    rcases hval with he|hh
    · rw[he];exact Or.inl hold
    · exact Or.inr hh
  · intro c hc
    rw[right_candidate_replace a dp p (j+1) c v (by omega),right_candidate_step a dp p j c (by omega)] at hc
    rw[hself]
    rcases hc with hc|⟨hv,he⟩
    · have hh:=hupper c hc;omega
    · have hh:=hdom.2 hv;omega


theorem left_skip (a dp:List Int) (p j:Int) (hp:0 ≤ p ∧ p < Zlength a) (hj:0 ≤ j ∧ j < p)
    (hl:Zlength dp=Zlength a) (h:ChoirLeftInnerProgress a dp p (j+1))
    (skip:Znth p a 0 ≤ Znth j a 0 ∨ Znth j dp 0+1 ≤ Znth p dp 0):ChoirLeftInnerProgress a dp p j := by
  have hh:=left_step a dp p j (Znth p dp 0) hp hj hl h (Or.inl rfl) ⟨le_refl _,by intro hv;rcases skip with hn|hv' <;> omega⟩
  simpa only[replace_Znth_Znth] using hh

theorem right_skip (a dp:List Int) (p j:Int) (hp:0 ≤ p ∧ p < Zlength a) (hj:p < j ∧ j < Zlength a)
    (hl:Zlength dp=Zlength a) (h:ChoirRightInnerProgress a dp p j)
    (skip:Znth p a 0 ≤ Znth j a 0 ∨ Znth j dp 0+1 ≤ Znth p dp 0):ChoirRightInnerProgress a dp p (j+1) := by
  have hh:=right_step a dp p j (Znth p dp 0) hp hj hl h (Or.inl rfl) ⟨le_refl _,by intro hv;rcases skip with hn|hv' <;> omega⟩
  simpa only[replace_Znth_Znth] using hh

theorem left_take (a dp:List Int) (p j:Int) (hp:0 ≤ p ∧ p < Zlength a) (hj:0 ≤ j ∧ j < p)
    (hl:Zlength dp=Zlength a) (h:ChoirLeftInnerProgress a dp p (j+1))
    (hv:Znth j a 0 < Znth p a 0) (ht:Znth p dp 0 < Znth j dp 0+1):
    ChoirLeftInnerProgress a (replace_Znth p (Znth j dp 0+1) dp) p j :=
  left_step a dp p j _ hp hj hl h (Or.inr ⟨hv,rfl⟩) ⟨by omega,fun _=>le_refl _⟩

theorem right_take (a dp:List Int) (p j:Int) (hp:0 ≤ p ∧ p < Zlength a) (hj:p < j ∧ j < Zlength a)
    (hl:Zlength dp=Zlength a) (h:ChoirRightInnerProgress a dp p j)
    (hv:Znth j a 0 < Znth p a 0) (ht:Znth p dp 0 < Znth j dp 0+1):
    ChoirRightInnerProgress a (replace_Znth p (Znth j dp 0+1) dp) p (j+1) :=
  right_step a dp p j _ hp hj hl h (Or.inr ⟨hv,rfl⟩) ⟨by omega,fun _=>le_refl _⟩

theorem left_empty (a dp:List Int) (hl:Zlength dp=Zlength a) (h:Forall (Eq 1) dp):ChoirDPLeftPrefix a dp 0 := by
  refine ⟨by intro k hk;omega,?_⟩
  rw[sublist_self dp (Zlength a) hl.symm];exact h

theorem right_empty (a dp:List Int) (hl:Zlength dp=Zlength a) (h:Forall (Eq 1) dp):ChoirDPRightSuffix a dp (Zlength a) := by
  refine ⟨by intro k hk;omega,?_⟩
  rw[sublist_self dp (Zlength a) hl.symm];exact h

theorem peak_unique (a:List Int) (p u v:Int) (hu:ChoirPeakLength a p u) (hv:ChoirPeakLength a p v):u=v := by
  obtain ⟨l,r,hl,hr,he⟩:=hu
  obtain ⟨l',r',hl',hr',he'⟩:=hv
  have hh:=max_unique hl hl';have hh':=max_unique hr hr';omega

theorem peak_bounds (a:List Int) (p v:Int) (h:ChoirPeakLength a p v):1 ≤ v ∧ v ≤ Zlength a := by
  obtain ⟨l,r,hl,hr,he⟩:=h
  have hb:=left_bounds a p l hl;have hb':=right_bounds a p r hr;omega

theorem best_step (a:List Int) (k best value:Int) (hk:0 ≤ k ∧ k < Zlength a)
    (h:ChoirBestPrefix a k best) (hv:ChoirPeakLength a k value):ChoirBestPrefix a (k+1) (max best value) := by
  right;refine ⟨by omega,LIS.max_id.mpr ⟨?_,?_⟩⟩
  · rcases le_total best value with hle|hle
    · rw[max_eq_right hle];exact ⟨k,by omega,hv⟩
    · rw[max_eq_left hle]
      rcases h with ⟨hk0,hbest⟩|⟨hkpos,hm⟩
      · have hb:=peak_bounds a k value hv;omega
      · obtain ⟨⟨p,hp,hpv⟩,_⟩:=LIS.max_id.mp hm
        exact ⟨p,by omega,hpv⟩
  · rintro c ⟨p,hp,hpc⟩
    by_cases he:p=k
    · subst p;have hc:=peak_unique a k c value hpc hv;rw[hc];exact le_max_right _ _
    · rcases h with ⟨hk0,_⟩|⟨_,hm⟩
      · omega
      · have hh:=(LIS.max_id.mp hm).2 c ⟨p,by omega,hpc⟩
        exact le_trans hh (le_max_left _ _)

theorem best_bounds (a:List Int) (limit value:Int) (hl:0 ≤ limit ∧ limit ≤ Zlength a)
    (h:ChoirBestPrefix a limit value):0 ≤ value ∧ value ≤ Zlength a := by
  rcases h with ⟨he,hv⟩|⟨hp,hm⟩
  · omega
  · obtain ⟨⟨p,hp,hv⟩,_⟩:=LIS.max_id.mp hm
    have hh:=peak_bounds a p value hv;omega

theorem minimum_removals (a left right:List Int) (best:Int) (hn:0 < Zlength a)
    (hl:ChoirDPLeftPrefix a left (Zlength a)) (hr:ChoirDPRightSuffix a right 0)
    (hbest:ChoirBestPrefix a (Zlength a) best):ChoirMinimumRemovals a (Zlength a-best) := by
  rcases hbest with ⟨he,_⟩|⟨_,hm⟩
  · omega
  obtain ⟨⟨p,hp,l,r,hlp,hrp,hval⟩,hub⟩:=LIS.max_id.mp hm
  obtain ⟨xs,⟨hx,hxu⟩,hxe⟩:=hlp
  obtain ⟨ys,⟨hy,hyu⟩,hye⟩:=hrp
  refine ⟨(xs,ys),⟨⟨p,hx,hy⟩,?_⟩,by change Zlength a-(Zlength xs+Zlength ys-1)=Zlength a-best;omega⟩
  rintro ⟨us,vs⟩ ⟨q,hqleft,hqright⟩
  have hq:=hqleft.1
  obtain ⟨bx,⟨hbx,hbxu⟩,hbxe⟩:=hl.1 q hq
  obtain ⟨by',⟨hby,hbyu⟩,hbye⟩:=hr.1 q hq
  have hh:=hub (Znth q left 0+Znth q right 0-1) ⟨q,hq,Znth q left 0,Znth q right 0,hl.1 q hq,hr.1 q hq,rfl⟩
  have hle:=hbxu us hqleft;have hre:=hbyu vs hqright
  change Zlength a-(Zlength xs+Zlength ys-1) ≤ Zlength a-(Zlength us+Zlength vs-1)
  omega



theorem left_inner_bounds (a dp:List Int) (p j:Int) (hj:0 ≤ j ∧ j ≤ p)
    (h:ChoirLeftInnerProgress a dp p j):1 ≤ Znth p dp 0 ∧ Znth p dp 0 ≤ p+1 := by
  have hm:=(LIS.max_id.mp h.2.2).1
  rcases hm with he|⟨k,hk,hv,he⟩
  · omega
  · have hh:=left_bounds a k (Znth k dp 0) (h.1 k (by omega));omega

theorem right_inner_bounds (a dp:List Int) (p j:Int) (hp:0 ≤ p ∧ p < Zlength a)
    (hj:p+1 ≤ j ∧ j ≤ Zlength a) (h:ChoirRightInnerProgress a dp p j):
    1 ≤ Znth p dp 0 ∧ Znth p dp 0 ≤ Zlength a-p := by
  have hm:=(LIS.max_id.mp h.2.2).1
  rcases hm with he|⟨k,hk,hv,he⟩
  · omega
  · have hh:=right_bounds a k (Znth k dp 0) (h.1 k (by omega));omega

theorem ones_snoc (xs:List Int) (h:Forall (Eq 1) xs):Forall (Eq 1) (xs++[1]) := by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  rcases List.mem_append.mp hx with hx|hx
  · exact h.mem hx
  · exact (List.mem_singleton.mp hx).symm

end SimpleC.EE.LLM_bench.Algorithms.choir_singing.choir_singing_lib
