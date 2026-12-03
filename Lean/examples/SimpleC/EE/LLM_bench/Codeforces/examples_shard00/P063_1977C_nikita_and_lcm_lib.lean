import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib
open AUXLib
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P
namespace Geo
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib (mem_index nth_mem)
end Geo
def CommonMultipleOfChosen (a:List Int) (indices:Int       →       Prop) (x:Int):Prop:=∀i,indices i       →       Znth i a 0∣x
def LeastCommonOfChosen (a:List Int) (indices:Int       →       Prop) (x:Int):Prop:=
  1≤x ∧ CommonMultipleOfChosen a indices x ∧ ∀candidate,1≤candidate       →       CommonMultipleOfChosen a indices candidate       →       x∣candidate
def SpecialChoice (a:List Int) (indices:Int       →       Prop):Prop:=
  (∀i,indices i       →       0≤i ∧ i<Zlength a) ∧ ∃x,LeastCommonOfChosen a indices x ∧ x∉a
noncomputable def ChosenCount (a:List Int) (indices:Int       →       Prop):Int:=((Finset.Ico 0 (Zlength a)).filter indices).card
noncomputable def Spec (a:List Int) (out:Int):Prop:=
  ((¬∃indices,SpecialChoice a indices) ∧ out=0) ∨
  ((∃indices,SpecialChoice a indices ∧ out=ChosenCount a indices) ∧ ∀indices,SpecialChoice a indices       →       ChosenCount a indices≤out)
def Pre (a:List Int):Prop:=(1≤Zlength a ∧ Zlength a≤2000) ∧ Forall (fun x=>1≤x ∧ x≤1000000000) a
def GcdValue (a b:Int):Int:=Z.gcd a b
def LcmValue (a b:Int):Int:=Int.lcm a b
def LcmCapValue (a b cap out:Int):Prop:=out=if LcmValue a b≤cap then LcmValue a b else cap+1
def CompareResult (a b out:Int):Prop:=(a>b ∧ out=1) ∨ (a<b ∧ out= -1) ∨ (a=b ∧ out=0)
def CopyMaxState (input copied:List Int) (processed mx:Int):Prop:=
  copied=sublist 0 processed input ∧ ((processed=0 ∧ mx=0) ∨ (0<processed ∧
    (∃i,0≤i ∧ i<processed ∧ mx=Znth i input 0) ∧ ∀i,0≤i ∧ i<processed       →       Znth i input 0≤mx))
def LcmPrefixState (values:List Int) (processed cap acc:Int):Prop:=
  ∃exactValue,LeastCommonOfChosen values (fun i=>0≤i ∧ i<processed) exactValue ∧ acc=if exactValue≤cap then exactValue else cap+1
def PrefixContains (values:List Int) (processed d:Int):Prop:=∃i,0≤i ∧ i<processed ∧ Znth i values 0=d
def PrefixDividingIndex (values:List Int) (d processed i:Int):Prop:=0≤i ∧ i<processed ∧ Znth i values 0∣d
noncomputable def DividingCount (values:List Int) (d processed:Int):Int:=((Finset.Ico 0 processed).filter (fun i=>Znth i values 0∣d)).card
noncomputable def DivisorScanState (values:List Int) (d processed present count acc:Int):Prop:=
  (present=0 ∨ present=1) ∧ (present=1 ↔ PrefixContains values processed d) ∧ count=DividingCount values d processed ∧
  ∃exactValue,LeastCommonOfChosen values (PrefixDividingIndex values d processed) exactValue ∧ acc=if exactValue≤d then exactValue else d+1
def FullDividingIndex (values:List Int) (d i:Int):Prop:=0≤i ∧ i<Zlength values ∧ Znth i values 0∣d
noncomputable def DivisorCandidateCount (values:List Int) (d count:Int):Prop:=
  d∉values ∧ count=DividingCount values d (Zlength values) ∧ LeastCommonOfChosen values (FullDividingIndex values d) d
def EnumeratedDivisor (mx q z d:Int):Prop:=
  (∃r,(1≤r ∧ r<q) ∧ r*r≤mx ∧ mx%r=0 ∧ (d=r ∨ d=mx/r)) ∨
  (mx%q=0 ∧ q*q≤mx ∧ ((1≤z ∧ d=q) ∨ (2≤z ∧ d=mx/q)))
noncomputable def EnumeratedScore (values:List Int) (mx q z score:Int):Prop:=score=0 ∨
  ∃d,EnumeratedDivisor mx q z d ∧ DivisorCandidateCount values d score
noncomputable def DivisorBestState (values:List Int) (mx q z ans:Int):Prop:=
  EnumeratedScore values mx q z ans ∧ ∀score,EnumeratedScore values mx q z score       →       score≤ans

theorem least_unique (a:List Int) (P:Int       →       Prop) (x y:Int)
    (hx:LeastCommonOfChosen a P x) (hy:LeastCommonOfChosen a P y):x=y := by
  have hxpos:=hx.1
  have hypos:=hy.1
  have hxy:=hx.2.2 y hy.1 hy.2.1
  have hyx:=hy.2.2 x hx.1 hx.2.1
  have hl:=Int.le_of_dvd (by omega:0<y) hxy
  have hr:=Int.le_of_dvd (by omega:0<x) hyx
  omega

theorem least_empty (a:List Int):LeastCommonOfChosen a (fun _=>False) 1 := by
  exact ⟨le_refl _,fun _ h=>h.elim,fun _ _ _=>one_dvd _⟩

theorem least_congr (a:List Int) (P Q:Int       →       Prop) (x:Int) (he:∀i,P i↔Q i)
    (hx:LeastCommonOfChosen a P x):LeastCommonOfChosen a Q x := by
  refine ⟨hx.1,?_,?_⟩
  · intro i hi
    exact hx.2.1 i ((he i).mpr hi)
  · intro y hy hc
    exact hx.2.2 y hy (fun i hi=>hc i ((he i).mp hi))

theorem least_add (a:List Int) (P:Int       →       Prop) (i x:Int) (hx:LeastCommonOfChosen a P x) (hi:1≤Znth i a 0):
    LeastCommonOfChosen a (fun j=>P j ∨ j=i) (LcmValue x (Znth i a 0)) := by
  have hxpos:=hx.1
  have hpos:0<Int.lcm x (Znth i a 0):=Int.lcm_pos_iff.mpr ⟨by omega,by omega⟩
  refine ⟨by unfold LcmValue;omega,?_,?_⟩
  · intro j hj
    rcases hj with h|rfl
    · exact dvd_trans (hx.2.1 j h) (Int.dvd_lcm_left _ _)
    · exact Int.dvd_lcm_right _ _
  · intro y hy hc
    exact Int.coe_lcm_dvd_iff.mpr ⟨hx.2.2 y hy (fun j hj=>hc j (Or.inl hj)),hc i (Or.inr rfl)⟩

theorem chosen_bounds (a:List Int) (P:Int       →       Prop):0≤ChosenCount a P ∧ ChosenCount a P≤Zlength a := by
  have hh:=Finset.card_le_card (Finset.filter_subset (s:=Finset.Ico 0 (Zlength a)) P)
  rw[Int.card_Ico] at hh
  have hn:=Zlength_nonneg a
  unfold ChosenCount
  omega

theorem chosen_all (a:List Int):ChosenCount a (fun i=>0≤i ∧ i<Zlength a)=Zlength a := by
  calc
    ChosenCount a (fun i=>0≤i ∧ i<Zlength a)=((Finset.Ico 0 (Zlength a)).card:Int) := by
      unfold ChosenCount
      congr 2
      ext i
      simp only[Finset.mem_filter,Finset.mem_Ico,and_self]
    _=Zlength a := by
      rw[Int.card_Ico]
      have hn:=Zlength_nonneg a
      omega

theorem whole_special (a:List Int) (x:Int)
    (hx:LeastCommonOfChosen a (fun i=>0≤i ∧ i<Zlength a) x) (ha:x∉a):Spec a (Zlength a) := by
  right
  refine ⟨⟨(fun i=>0≤i ∧ i<Zlength a),⟨fun _ h=>h,x,hx,ha⟩,(chosen_all a).symm⟩,?_⟩
  intro P hp
  exact (chosen_bounds a P).2

theorem lcm_positive (x y:Int) (hx:1≤x) (hy:1≤y):1≤LcmValue x y := by
  have hh:=Int.lcm_pos_iff.mpr ⟨(by omega:x≠0),(by omega:y≠0)⟩
  unfold LcmValue
  omega

theorem cap_bounds (x y cap out:Int) (hx:1≤x) (hy:1≤y) (hc:1≤cap)
    (ho:LcmCapValue x y cap out):1≤out ∧ out≤cap+1 := by
  have hp:=lcm_positive x y hx hy
  unfold LcmCapValue at ho
  split at ho <;> omega

theorem cap_congr (x y cap acc out:Int) (hx:1≤x) (hy:1≤y) (hc:1≤cap)
    (ha:acc=if x≤cap then x else cap+1) (ho:LcmCapValue acc y cap out):
    out=if LcmValue x y≤cap then LcmValue x y else cap+1 := by
  by_cases h:x≤cap
  · rw[if_pos h] at ha
    subst acc
    exact ho
  · rw[if_neg h] at ha
    subst acc
    have hp:=lcm_positive x y hx hy
    have hle:x≤LcmValue x y:=Int.le_of_dvd (by omega) (Int.dvd_lcm_left x y)
    have hp':=lcm_positive (cap+1) y (by omega) hy
    have hle':cap+1≤LcmValue (cap+1) y:=Int.le_of_dvd (by omega) (Int.dvd_lcm_left (cap+1) y)
    rw[if_neg (by omega)]
    unfold LcmCapValue at ho
    rw[if_neg (by omega)] at ho
    exact ho

theorem prefix_initial (a:List Int) (cap:Int) (hc:1≤cap):LcmPrefixState a 0 cap 1 := by
  refine ⟨1,least_congr a (fun _=>False) (fun i=>0≤i ∧ i<0) 1 (by intro i;constructor;exact False.elim;intro h;omega) (least_empty a),?_⟩
  rw[if_pos hc]

theorem prefix_step (a:List Int) (i cap acc out:Int) (hi:0≤i) (hc:1≤cap)
    (hv:1≤Znth i a 0) (hs:LcmPrefixState a i cap acc) (ho:LcmCapValue acc (Znth i a 0) cap out):
    LcmPrefixState a (i+1) cap out := by
  obtain ⟨x,hx,ha⟩:=hs
  refine ⟨LcmValue x (Znth i a 0),?_,cap_congr x (Znth i a 0) cap acc out hx.1 hv hc ha ho⟩
  exact least_congr a _ _ _ (by intro j;omega) (least_add a (fun j=>0≤j ∧ j<i) i x hx hv)

theorem copy_initial (a:List Int):CopyMaxState a [] 0 0 := by
  refine ⟨?_,Or.inl ⟨rfl,rfl⟩⟩
  exact (Zsublist_nil a 0 0 (le_refl _)).symm

theorem copy_append (a copied:List Int) (i:Int) (hi:0≤i ∧ i<Zlength a)
    (hc:copied=sublist 0 i a):copied++[Znth i a 0]=sublist 0 (i+1) a := by
  rw[hc,sublist_split 0 (i+1) i a (by omega) (by omega),sublist_single 0 i a hi]

theorem copy_high (a copied:List Int) (i mx:Int) (hi:0≤i ∧ i<Zlength a)
    (hs:CopyMaxState a copied i mx) (hv:mx<Znth i a 0):
    CopyMaxState a (copied++[Znth i a 0]) (i+1) (Znth i a 0) := by
  refine ⟨copy_append a copied i hi hs.1,Or.inr ⟨by omega,⟨i,by omega,by omega,rfl⟩,?_⟩⟩
  intro j hj
  by_cases h:j<i
  · rcases hs.2 with hz|hp
    · omega
    · have hh:=hp.2.2 j ⟨hj.1,h⟩
      omega
  · have he:j=i:=by omega
    rw[he]

theorem copy_low (a copied:List Int) (i mx:Int) (hi:0≤i ∧ i<Zlength a)
    (hs:CopyMaxState a copied i mx) (hpos:1≤Znth i a 0) (hv:Znth i a 0≤mx):
    CopyMaxState a (copied++[Znth i a 0]) (i+1) mx := by
  rcases hs.2 with hz|hp
  · omega
  · obtain ⟨j,hj0,hji,hjv⟩:=hp.2.1
    refine ⟨copy_append a copied i hi hs.1,Or.inr ⟨by omega,⟨j,hj0,by omega,hjv⟩,?_⟩⟩
    intro t ht
    by_cases h:t<i
    · exact hp.2.2 t ⟨ht.1,h⟩
    · have he:t=i:=by omega
      rw[he]
      exact hv

theorem copy_complete (a copied:List Int) (n mx:Int) (hn:n=Zlength a) (hp:1≤n)
    (hs:CopyMaxState a copied n mx) (hb:∀i,0≤i ∧ i<n       →       1≤Znth i a 0):
    copied=a ∧ 1≤mx ∧ mx∈a ∧ (∀x,x∈a       →       x≤mx) := by
  have he:copied=a:=hs.1.trans (sublist_self a n hn)
  rcases hs.2 with hz|hp'
  · omega
  · obtain ⟨i,hi0,hin,hiv⟩:=hp'.2.1
    have hpos:=hb i ⟨hi0,hin⟩
    refine ⟨he,by omega,?_,?_⟩
    · rw[hiv]
      exact Geo.nth_mem a i (by omega)
    · intro x hx
      obtain ⟨j,hj,heq⟩:=Geo.mem_index a x hx
      rw[←heq]
      exact hp'.2.2 j (by omega)

theorem prefix_outside (a:List Int) (mx acc:Int) (hp:1≤mx) (hm:mx∈a)
    (hupper:∀x,x∈a       →       x≤mx) (hs:LcmPrefixState a (Zlength a) mx acc) (hne:acc≠mx):Spec a (Zlength a) := by
  obtain ⟨x,hx,ha⟩:=hs
  have hxpos:=hx.1
  obtain ⟨i,hi,he⟩:=Geo.mem_index a mx hm
  have hd:mx∣x:=by rw[←he];exact hx.2.1 i hi
  have hmx:mx≤x:=Int.le_of_dvd (by omega) hd
  have hgt:mx<x := by
    by_contra h
    have hh:x=mx:=by omega
    rw[hh,if_pos (le_refl _)] at ha
    exact hne ha
  apply whole_special a x hx
  intro hin
  have hh:=hupper x hin
  omega

theorem pointwise_permutation (a b:List Int) (hp:a.Perm b) (lower upper:Int)
    (hb:∀i,0≤i ∧ i<Zlength a       →       lower≤Znth i a 0 ∧ Znth i a 0≤upper):
    ∀i,0≤i ∧ i<Zlength b       →       lower≤Znth i b 0 ∧ Znth i b 0≤upper := by
  intro i hi
  have hm:=hp.symm.mem_iff.mp (Geo.nth_mem b i hi)
  obtain ⟨j,hj,he⟩:=Geo.mem_index a (Znth i b 0) hm
  rw[←he]
  exact hb j hj

theorem dividing_zero (a:List Int) (d:Int):DividingCount a d 0=0 := by
  unfold DividingCount
  rw[Finset.Ico_self,Finset.filter_empty,Finset.card_empty]
  rfl

theorem dividing_step (a:List Int) (d i:Int) (hi:0≤i):
    DividingCount a d (i+1)=DividingCount a d i+if Znth i a 0∣d then 1 else 0 := by
  have he:Finset.Ico 0 (i+1)=insert i (Finset.Ico 0 i) := by
    ext j
    simp only[Finset.mem_Ico,Finset.mem_insert]
    omega
  unfold DividingCount
  rw[he,Finset.filter_insert]
  by_cases hd:Znth i a 0∣d
  · rw[if_pos hd,if_pos hd,Finset.card_insert_of_notMem (by simp only[Finset.mem_filter,Finset.mem_Ico];omega),Int.natCast_add,Int.natCast_one]
  · rw[if_neg hd,if_neg hd,Int.add_zero]

theorem dividing_bounds (a:List Int) (d i:Int) (hi:0≤i):0≤DividingCount a d i ∧ DividingCount a d i≤i := by
  have hh:=Finset.card_le_card (Finset.filter_subset (s:=Finset.Ico 0 i) (fun j=>Znth j a 0∣d))
  rw[Int.card_Ico] at hh
  unfold DividingCount
  omega

theorem contains_step (a:List Int) (i d:Int) (hi:0≤i):PrefixContains a (i+1) d ↔ PrefixContains a i d ∨ Znth i a 0=d := by
  constructor
  · rintro ⟨j,hj0,hji,hv⟩
    by_cases he:j=i
    · right;simpa only[he] using hv
    · exact Or.inl ⟨j,hj0,by omega,hv⟩
  · rintro (⟨j,hj0,hji,hv⟩|hv)
    · exact ⟨j,hj0,by omega,hv⟩
    · exact ⟨i,hi,by omega,hv⟩

theorem scan_initial (a:List Int) (d:Int) (hd:1≤d):DivisorScanState a d 0 0 0 1 := by
  refine ⟨Or.inl rfl,?_,(dividing_zero a d).symm,1,?_,?_⟩
  · constructor
    · omega
    · rintro ⟨i,hi0,hi,_⟩;omega
  · exact least_congr a (fun _=>False) (PrefixDividingIndex a d 0) 1
      (by intro i;unfold PrefixDividingIndex;constructor;exact False.elim;intro h;omega) (least_empty a)
  · rw[if_pos hd]

theorem scan_present_step (a:List Int) (d i present newPresent:Int) (hi:0≤i)
    (hb:present=0 ∨ present=1) (hp:present=1 ↔ PrefixContains a i d)
    (hn:(Znth i a 0=d ∧ newPresent=1) ∨ (Znth i a 0≠d ∧ newPresent=present)):
    (newPresent=0 ∨ newPresent=1) ∧ (newPresent=1 ↔ PrefixContains a (i+1) d) := by
  rw[contains_step a i d hi]
  rcases hn with ⟨hv,rfl⟩|⟨hv,rfl⟩
  · exact ⟨Or.inr rfl,⟨fun _=>Or.inr hv,fun _=>rfl⟩⟩
  · exact ⟨hb,⟨fun h=>Or.inl (hp.mp h),fun h=>h.elim hp.mpr (fun h=>False.elim (hv h))⟩⟩

theorem scan_dividing (a:List Int) (d i present count acc out newPresent:Int)
    (hi:0≤i) (hd:1≤d) (hv:1≤Znth i a 0) (hdiv:Znth i a 0∣d)
    (ho:LcmCapValue acc (Znth i a 0) d out) (hs:DivisorScanState a d i present count acc)
    (hn:(Znth i a 0=d ∧ newPresent=1) ∨ (Znth i a 0≠d ∧ newPresent=present)):
    DivisorScanState a d (i+1) newPresent (count+1) out := by
  obtain ⟨hb,hp,hc,x,hx,ha⟩:=hs
  have hpres:=scan_present_step a d i present newPresent hi hb hp hn
  refine ⟨hpres.1,hpres.2,?_,LcmValue x (Znth i a 0),?_,cap_congr x (Znth i a 0) d acc out hx.1 hv hd ha ho⟩
  · rw[dividing_step a d i hi,if_pos hdiv,hc]
  · apply least_congr a _ _ _ _ (least_add a (PrefixDividingIndex a d i) i x hx hv)
    intro j
    unfold PrefixDividingIndex
    constructor
    · rintro (h|rfl)
      · exact ⟨h.1,by omega,h.2.2⟩
      · exact ⟨hi,by omega,hdiv⟩
    · intro h
      by_cases he:j=i
      · exact Or.inr he
      · exact Or.inl ⟨h.1,by omega,h.2.2⟩

theorem scan_nondividing (a:List Int) (d i present count acc:Int) (hi:0≤i)
    (hne:Znth i a 0≠d) (hdiv:¬Znth i a 0∣d) (hs:DivisorScanState a d i present count acc):
    DivisorScanState a d (i+1) present count acc := by
  obtain ⟨hb,hp,hc,x,hx,ha⟩:=hs
  have hpres:=scan_present_step a d i present present hi hb hp (Or.inr ⟨hne,rfl⟩)
  refine ⟨hpres.1,hpres.2,?_,x,?_,ha⟩
  · rw[dividing_step a d i hi,if_neg hdiv,Int.add_zero]
    exact hc
  · apply least_congr a _ _ _ _ hx
    intro j
    unfold PrefixDividingIndex
    constructor
    · intro h;exact ⟨h.1,by omega,h.2.2⟩
    · intro h
      have he:j≠i:=by intro he;subst j;exact hdiv h.2.2
      exact ⟨h.1,by omega,h.2.2⟩

theorem dividing_filter (a:List Int) (d:Int):DividingCount a d (Zlength a)=((a.filter (fun v=>decide (v∣d))).length:Int) := by
  have hf:∀xs:List Int,((xs.filter (fun v=>decide (v∣d))).length:Int)=
      SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength xs) (fun i=>if Znth i xs 0∣d then 1 else 0) := by
    intro xs
    induction xs with
    | nil =>
      rw[Zlength_nil,SumLib.sum_Z_range_empty 0 0 _ (by omega)]
      rfl
    | cons v xs ih =>
      rw[SumLib.sum_Z_range_Znth_cons 0 v xs (fun x=>if x∣d then 1 else 0),←ih,List.filter_cons]
      by_cases hv:v∣d
      · rw[if_pos hv,if_pos (by simpa only[decide_eq_true_eq] using hv)]
        rw[List.length_cons,Int.natCast_add,Int.natCast_one]
        omega
      · rw[if_neg hv,if_neg (by simpa only[decide_eq_true_eq] using hv),Int.zero_add]
  rw[hf,SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.range_finset_sum]
  unfold DividingCount
  rw[←Finset.sum_boole]

theorem dividing_permutation (a b:List Int) (d:Int) (hp:a.Perm b):DividingCount a d (Zlength a)=DividingCount b d (Zlength b) := by
  rw[dividing_filter,dividing_filter]
  exact_mod_cast (hp.filter (fun v=>decide (v∣d))).length_eq

theorem full_common_mem (a:List Int) (d x:Int):CommonMultipleOfChosen a (FullDividingIndex a d) x ↔ ∀v,v∈a     →     v∣d     →     v∣x := by
  constructor
  · intro h v hv hd
    obtain ⟨i,hi,he⟩:=Geo.mem_index a v hv
    rw[←he] at hd ⊢
    exact h i ⟨hi.1,hi.2,hd⟩
  · intro h i hi
    exact h (Znth i a 0) (Geo.nth_mem a i ⟨hi.1,hi.2.1⟩) hi.2.2

theorem full_least_permutation (a b:List Int) (d x:Int) (hp:a.Perm b)
    (hx:LeastCommonOfChosen a (FullDividingIndex a d) x):LeastCommonOfChosen b (FullDividingIndex b d) x := by
  have hcommon:∀y,CommonMultipleOfChosen a (FullDividingIndex a d) y ↔ CommonMultipleOfChosen b (FullDividingIndex b d) y := by
    intro y
    rw[full_common_mem,full_common_mem]
    exact ⟨fun h v hv hd=>h v (hp.mem_iff.mpr hv) hd,fun h v hv hd=>h v (hp.mem_iff.mp hv) hd⟩
  exact ⟨hx.1,(hcommon x).mp hx.2.1,fun y hy hc=>hx.2.2 y hy ((hcommon y).mpr hc)⟩

theorem candidate_permutation (a b:List Int) (d score:Int) (hp:a.Perm b)
    (hc:DivisorCandidateCount a d score):DivisorCandidateCount b d score := by
  refine ⟨fun h=>hc.1 (hp.mem_iff.mpr h),?_,full_least_permutation a b d d hp hc.2.2⟩
  exact hc.2.1.trans (dividing_permutation a b d hp)

theorem contains_full (a:List Int) (d:Int):PrefixContains a (Zlength a) d ↔ d∈a := by
  constructor
  · rintro ⟨i,hi0,hil,he⟩
    rw[←he]
    exact Geo.nth_mem a i ⟨hi0,hil⟩
  · intro h
    obtain ⟨i,hi,he⟩:=Geo.mem_index a d h
    exact ⟨i,hi.1,hi.2,he⟩

theorem scan_exact (a:List Int) (d i present count acc:Int) (hd:1≤d)
    (hs:DivisorScanState a d i present count acc):
    LeastCommonOfChosen a (PrefixDividingIndex a d i) acc := by
  obtain ⟨_,_,_,x,hx,ha⟩:=hs
  have hdvd:x∣d:=hx.2.2 d hd (fun _ h=>h.2.2)
  have hle:x≤d:=Int.le_of_dvd (by omega) hdvd
  rw[if_pos hle] at ha
  rw[ha]
  exact hx

theorem scan_candidate (a:List Int) (d present count acc:Int) (hd:1≤d)
    (hs:DivisorScanState a d (Zlength a) present count acc) (hp:present≠1) (ha:acc=d):DivisorCandidateCount a d count := by
  refine ⟨?_,hs.2.2.1,?_⟩
  · intro hm
    exact hp (hs.2.1.mpr ((contains_full a d).mpr hm))
  · have hh:=scan_exact a d (Zlength a) present count acc hd hs
    rw[ha] at hh
    exact hh

theorem scan_ineligible_present (a:List Int) (d present count acc:Int)
    (hs:DivisorScanState a d (Zlength a) present count acc) (hp:present=1):
    ∀score,¬DivisorCandidateCount a d score := by
  intro score hc
  exact hc.1 ((contains_full a d).mp (hs.2.1.mp hp))

theorem scan_ineligible_lcm (a:List Int) (d present count acc:Int) (hd:1≤d)
    (hs:DivisorScanState a d (Zlength a) present count acc) (ha:acc≠d):
    ∀score,¬DivisorCandidateCount a d score := by
  intro score hc
  exact ha (least_unique a (FullDividingIndex a d) acc d (scan_exact a d (Zlength a) present count acc hd hs) hc.2.2)

theorem enum_step (mx q z d x:Int) (hz:0≤z ∧ z<2) (hm:mx%q=0) (hq:q*q≤mx)
    (hd:d=Znth z [q,mx/q] 0):EnumeratedDivisor mx q (z+1) x ↔ EnumeratedDivisor mx q z x ∨ x=d := by
  have hcase:z=0 ∨ z=1:=by omega
  constructor
  · rintro (hp|⟨_,_,hc⟩)
    · exact Or.inl (Or.inl hp)
    · rcases hcase with rfl|rfl
      · change d=q at hd
        rcases hc with h|h
        · exact Or.inr (h.2.trans hd.symm)
        · omega
      · change d=mx/q at hd
        rcases hc with h|h
        · exact Or.inl (Or.inr ⟨hm,hq,Or.inl ⟨by omega,h.2⟩⟩)
        · exact Or.inr (h.2.trans hd.symm)
  · rintro ((hp|⟨_,_,hc⟩)|he)
    · exact Or.inl hp
    · exact Or.inr ⟨hm,hq,hc.elim (fun h=>Or.inl ⟨by omega,h.2⟩) (fun h=>Or.inr ⟨by omega,h.2⟩)⟩
    · rcases hcase with rfl|rfl
      · change d=q at hd
        exact Or.inr ⟨hm,hq,Or.inl ⟨by omega,he.trans hd⟩⟩
      · change d=mx/q at hd
        exact Or.inr ⟨hm,hq,Or.inr ⟨by omega,he.trans hd⟩⟩

theorem score_step (a:List Int) (mx q z d score:Int) (hz:0≤z ∧ z<2) (hm:mx%q=0) (hq:q*q≤mx)
    (hd:d=Znth z [q,mx/q] 0):EnumeratedScore a mx q (z+1) score ↔ EnumeratedScore a mx q z score ∨ DivisorCandidateCount a d score := by
  constructor
  · rintro (hs|⟨x,hx,hc⟩)
    · exact Or.inl (Or.inl hs)
    · rcases (enum_step mx q z d x hz hm hq hd).mp hx with h|rfl
      · exact Or.inl (Or.inr ⟨x,h,hc⟩)
      · exact Or.inr hc
  · rintro ((hs|⟨x,hx,hc⟩)|hc)
    · exact Or.inl hs
    · exact Or.inr ⟨x,(enum_step mx q z d x hz hm hq hd).mpr (Or.inl hx),hc⟩
    · exact Or.inr ⟨d,(enum_step mx q z d d hz hm hq hd).mpr (Or.inr rfl),hc⟩

theorem best_take (a:List Int) (mx q z d old score:Int) (hz:0≤z ∧ z<2) (hm:mx%q=0) (hq:q*q≤mx)
    (hd:d=Znth z [q,mx/q] 0) (hb:DivisorBestState a mx q z old)
    (hc:DivisorCandidateCount a d score) (hlt:old<score):DivisorBestState a mx q (z+1) score := by
  refine ⟨(score_step a mx q z d score hz hm hq hd).mpr (Or.inr hc),?_⟩
  intro other ho
  rcases (score_step a mx q z d other hz hm hq hd).mp ho with h|h
  · have hh:=hb.2 other h;omega
  · have he:=h.2.1.trans hc.2.1.symm
    omega

theorem best_skip (a:List Int) (mx q z d old:Int) (hz:0≤z ∧ z<2) (hm:mx%q=0) (hq:q*q≤mx)
    (hd:d=Znth z [q,mx/q] 0) (hb:DivisorBestState a mx q z old)
    (hc:∀score,DivisorCandidateCount a d score     →     score≤old):DivisorBestState a mx q (z+1) old := by
  refine ⟨(score_step a mx q z d old hz hm hq hd).mpr (Or.inl hb.1),?_⟩
  intro score hs
  exact ((score_step a mx q z d score hz hm hq hd).mp hs).elim (hb.2 score) (hc score)

theorem best_initial (a:List Int) (mx:Int):DivisorBestState a mx 1 0 0 := by
  refine ⟨Or.inl rfl,?_⟩
  rintro score (hs|⟨d,he,_⟩)
  · omega
  · rcases he with ⟨r,hr,_,_,_⟩|⟨_,_,h⟩
    · omega
    · rcases h with h|h <;> omega

theorem enum_advance (mx q z:Int) (hq:1≤q)
    (hc:(mx%q=0 ∧ q*q≤mx ∧ 2≤z) ∨ (mx%q≠0 ∧ z=0)):
    ∀d,EnumeratedDivisor mx q z d ↔ EnumeratedDivisor mx (q+1) 0 d := by
  intro d
  constructor
  · rintro (⟨r,hr,hs,hm,hd⟩|⟨hm,hs,hd⟩)
    · exact Or.inl ⟨r,⟨hr.1,by omega⟩,hs,hm,hd⟩
    · exact Or.inl ⟨q,⟨hq,by omega⟩,hs,hm,hd.elim (fun h=>Or.inl h.2) (fun h=>Or.inr h.2)⟩
  · rintro (⟨r,hr,hs,hm,hd⟩|⟨_,_,hd⟩)
    · by_cases he:r=q
      · subst r
        rcases hc with ⟨_,_,hz⟩|⟨hn,_⟩
        · exact Or.inr ⟨hm,hs,hd.elim (fun h=>Or.inl ⟨by omega,h⟩) (fun h=>Or.inr ⟨hz,h⟩)⟩
        · exact False.elim (hn hm)
      · exact Or.inl ⟨r,⟨hr.1,by omega⟩,hs,hm,hd⟩
    · rcases hd with h|h <;> omega

theorem best_advance (a:List Int) (mx q z ans:Int) (hq:1≤q)
    (hc:(mx%q=0 ∧ q*q≤mx ∧ 2≤z) ∨ (mx%q≠0 ∧ z=0)) (hb:DivisorBestState a mx q z ans):
    DivisorBestState a mx (q+1) 0 ans := by
  have he:∀score,EnumeratedScore a mx q z score ↔ EnumeratedScore a mx (q+1) 0 score := by
    intro score
    unfold EnumeratedScore
    simp only[enum_advance mx q z hq hc]
  exact ⟨(he ans).mp hb.1,fun score hs=>hb.2 score ((he score).mpr hs)⟩

theorem enum_complete (mx q d:Int) (hm:1≤mx) (hq:1≤q) (habove:mx<q*q)
    (hbelow:(q-1)*(q-1)≤mx) (hd:1≤d) (hdiv:d∣mx):EnumeratedDivisor mx q 0 d := by
  obtain ⟨k,hk⟩:=hdiv
  have hkpos:1≤k:=by nlinarith
  by_cases h:d<q
  · refine Or.inl ⟨d,⟨hd,h⟩,?_,Int.emod_eq_zero_of_dvd ⟨k,hk⟩,Or.inl rfl⟩
    nlinarith
  · have hkq:k<q:=by nlinarith
    have hdq:q≤d:=by omega
    refine Or.inl ⟨k,⟨hkpos,hkq⟩,?_,Int.emod_eq_zero_of_dvd ⟨d,by nlinarith⟩,Or.inr ?_⟩
    · nlinarith
    · rw[hk,Int.mul_ediv_cancel d (by omega:k≠0)]

theorem prefix_full_exact (a:List Int) (mx:Int) (hs:LcmPrefixState a (Zlength a) mx mx):
    LeastCommonOfChosen a (fun i=>0≤i ∧ i<Zlength a) mx := by
  obtain ⟨x,hx,ha⟩:=hs
  split at ha
  · rw[ha];exact hx
  · omega

theorem special_divisor (a:List Int) (mx:Int)
    (hm:LeastCommonOfChosen a (fun i=>0≤i ∧ i<Zlength a) mx)
    (P:Int    →    Prop) (hp:SpecialChoice a P):
    ∃d,1≤d ∧ d∣mx ∧ DivisorCandidateCount a d (DividingCount a d (Zlength a)) ∧ ChosenCount a P≤DividingCount a d (Zlength a) := by
  obtain ⟨hbounded,d,hd,hnot⟩:=hp
  have hdiv:d∣mx:=hd.2.2 mx hm.1 (fun i hi=>hm.2.1 i (hbounded i hi))
  have hfull:LeastCommonOfChosen a (FullDividingIndex a d) d := by
    refine ⟨hd.1,fun _ h=>h.2.2,?_⟩
    intro y hy hc
    exact hd.2.2 y hy (fun i hi=>hc i ⟨(hbounded i hi).1,(hbounded i hi).2,hd.2.1 i hi⟩)
  refine ⟨d,hd.1,hdiv,⟨hnot,rfl,hfull⟩,?_⟩
  have hsub:(Finset.Ico 0 (Zlength a)).filter P ⊆ (Finset.Ico 0 (Zlength a)).filter (fun i=>Znth i a 0∣d) := by
    intro i hi
    obtain ⟨hi,hpi⟩:=Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hi,hd.2.1 i hpi⟩
  unfold ChosenCount DividingCount
  exact_mod_cast Finset.card_le_card hsub

theorem candidate_special (a:List Int) (d score:Int) (hc:DivisorCandidateCount a d score):
    SpecialChoice a (FullDividingIndex a d) ∧ score=ChosenCount a (FullDividingIndex a d) := by
  refine ⟨⟨fun _ h=>⟨h.1,h.2.1⟩,d,hc.2.2,hc.1⟩,hc.2.1.trans ?_⟩
  unfold DividingCount ChosenCount
  congr 2
  ext i
  simp only[Finset.mem_filter,Finset.mem_Ico,FullDividingIndex]
  tauto

theorem best_complete (a:List Int) (mx q ans:Int) (hm:1≤mx) (hq:1≤q) (habove:mx<q*q)
    (hbelow:(q-1)*(q-1)≤mx) (hlcm:LeastCommonOfChosen a (fun i=>0≤i ∧ i<Zlength a) mx)
    (hb:DivisorBestState a mx q 0 ans):Spec a ans := by
  have hbound:∀P,SpecialChoice a P    →    ChosenCount a P≤ans := by
    intro P hp
    obtain ⟨d,hd,hdiv,hc,hcount⟩:=special_divisor a mx hlcm P hp
    have hs:=hb.2 (DividingCount a d (Zlength a)) (Or.inr ⟨d,enum_complete mx q d hm hq habove hbelow hd hdiv,hc⟩)
    omega
  by_cases hs:∃P,SpecialChoice a P
  · right
    refine ⟨?_,hbound⟩
    rcases hb.1 with hz|⟨d,_,hc⟩
    · obtain ⟨P,hp⟩:=hs
      have hb':=hbound P hp
      have hn:=(chosen_bounds a P).1
      exact ⟨P,hp,by omega⟩
    · exact ⟨FullDividingIndex a d,(candidate_special a d ans hc).1,(candidate_special a d ans hc).2⟩
  · left
    refine ⟨hs,?_⟩
    rcases hb.1 with hz|⟨d,_,hc⟩
    · exact hz
    · exact False.elim (hs ⟨FullDividingIndex a d,(candidate_special a d ans hc).1⟩)

theorem gcd_step (a b:Int) (hb:0<b):GcdValue b (Z.rem a b)=GcdValue a b := by
  unfold GcdValue
  rw[Z.gcd_comm b,Z.gcd_rem a b (by omega),Z.gcd_comm b]

theorem gcd_zero (a:Int) (ha:0≤a):GcdValue a 0=a := by
  unfold GcdValue
  rw[Z.gcd_0_r,(Z.abs_eq_iff a).mpr ha]

theorem gcd_bounds (a b:Int) (ha:1≤a) (hb:1≤b):1≤GcdValue a b ∧ GcdValue a b≤b ∧ GcdValue a b∣a := by
  have hp:=Int.gcd_pos_of_ne_zero_left b (by omega:a≠0)
  refine ⟨?_,Int.gcd_le_right a (by omega),Int.gcd_dvd_left a b⟩
  change 1≤(Int.gcd a b:Int)
  omega

theorem quot_eq_div (x y:Int) (hx:0≤x):Z.quot x y=x/y := Int.tdiv_eq_ediv_of_nonneg hx

theorem rem_eq_mod (x y:Int) (hx:0≤x):Z.rem x y=x%y := Int.tmod_eq_emod_of_nonneg hx

theorem lcm_quotient (a b:Int) (ha:1≤a) (hb:1≤b):LcmValue a b=Z.quot a (GcdValue a b)*b := by
  rw[quot_eq_div a _ (by omega)]
  have hg:=gcd_bounds a b ha hb
  have he:(GcdValue a b)*LcmValue a b=a*b := by
    have hh:=Int.gcd_mul_lcm a b
    have hh':(Int.gcd a b:Int)*(Int.lcm a b:Int)=(a.natAbs:Int)*(b.natAbs:Int):=by exact_mod_cast hh
    rw[Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (by omega:0≤a),abs_of_nonneg (by omega:0≤b)] at hh'
    exact hh'
  have hc:a/(GcdValue a b)*(GcdValue a b)=a:=Int.ediv_mul_cancel hg.2.2
  nlinarith

theorem two_divisors_bounds (mx q z d:Int) (hm:1≤mx) (hq:1≤q) (hs:q*q≤mx)
    (hz:0≤z ∧ z<2) (hd:d=Znth z [q,mx/q] 0):1≤d ∧ d≤mx := by
  have hqmx:q≤mx:=by nlinarith
  have hdivlo:1≤mx/q:=(Int.le_ediv_iff_mul_le (by omega)).mpr (by omega)
  have hdivhi:mx/q≤mx:=Int.ediv_le_self q (by omega)
  have hcase:z=0 ∨ z=1:=by omega
  rcases hcase with rfl|rfl
  · change d=q at hd;omega
  · change d=mx/q at hd;omega

theorem copy_length (a copied:List Int) (i mx:Int) (hi:0≤i ∧ i≤Zlength a) (hs:CopyMaxState a copied i mx):Zlength copied=i := by
  rw[hs.1]
  have hh:=ListLib.Zlength_sublist 0 i a ⟨le_refl _,hi.1⟩ hi.2
  change Zlength (sublist 0 i a)=i-0 at hh
  omega

theorem copy_last_read (a copied:List Int) (i mx:Int) (hi:0≤i ∧ i<Zlength a) (hs:CopyMaxState a copied i mx):
    Znth (i-0) (copied++[Znth i a 0]) 0=Znth i a 0 := by
  have hl:=copy_length a copied i mx ⟨hi.1,by omega⟩ hs
  rw[Int.sub_zero,app_Znth2 0 copied _ i (by omega),hl,Int.sub_self]
  rfl

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P063_1977C_nikita_and_lcm_lib
