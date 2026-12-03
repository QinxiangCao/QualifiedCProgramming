import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import AUXLib.ListLib.NPerm
import SumLib.ZRange
import MaxMinLib.Interface
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib
open AUXLib MaxMinLib

def MedianOf (a : List Int) (m : Int) : Prop := ∃ s,s.Perm a ∧ mono_nondec s ∧ m=Znth (Z.div (Zlength a) 2) s 0
def ReachMedian (a : List Int) (k m : Int) : Prop := ∃ b,Zlength b=Zlength a ∧
  (∀ i,0≤i ∧ i<Zlength a → Znth i a 0≤Znth i b 0) ∧ sum b-sum a≤k ∧ MedianOf b m
def Pre (_k : Int) (a : List Int) : Prop := decide (Zlength a%2=0)=false
def Spec (k : Int) (a : List Int) (out : Int) : Prop := max_value_of_subset (·≤·) (ReachMedian a k) id out
def MedianRaiseCost (s : List Int) (m : Int) : Int := sum ((sublist (Z.div (Zlength s) 2) (Zlength s) s).map (fun x=>max 0 (m-x)))
def MedianCostPrefix (s : List Int) (m i need : Int) : Prop := need=sum ((sublist (Z.div (Zlength s) 2) i s).map (fun x=>max 0 (m-x)))
def MedianSearchBounds (values : List Int) (k lo hi : Int) : Prop := ReachMedian values k lo ∧ ∀ c,hi<c → ¬ReachMedian values k c

theorem half_eq (n : Int) : Z.div n 2=n/2 := Int.fdiv_eq_ediv_of_nonneg n (by omega)
theorem quot_half (n : Int) (hn:0≤n) : Z.quot n 2=Z.div n 2 := by
  rw[half_eq];exact Int.tdiv_eq_ediv_of_nonneg hn
theorem half_bounds (s : List Int) : 0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2≤Zlength s := by
  rw[half_eq];have h:=Zlength_nonneg s;omega
theorem half_inside (s : List Int) (hn:1≤Zlength s) : 0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2<Zlength s := by rw[half_eq];omega

theorem perm_length (a b : List Int) (h:a.Perm b) : Zlength a=Zlength b := congrArg Int.ofNat h.length_eq
theorem sum_perm (a b : List Int) (h:a.Perm b) : sum a=sum b := by
  induction h with
  | nil => rfl
  | @cons x a b h ih => change x+sum a=x+sum b;rw[ih]
  | swap x y xs => change y+(x+sum xs)=x+(y+sum xs);omega
  | trans h1 h2 ih1 ih2 => exact ih1.trans ih2

theorem match_iff (a b : List Int) : Forall2 (·≤·) a b ↔ Zlength a=Zlength b ∧ ∀ i,0≤i ∧ i<Zlength a → Znth i a 0≤Znth i b 0 := by
  rw[Forall2_nth_iff Int Int (·≤·) a b 0 0]
  constructor
  · rintro ⟨hl,hp⟩;refine ⟨congrArg Int.ofNat hl,?_⟩
    intro i hi;exact hp i.toNat (by change 0≤i ∧ i<(a.length:Int) at hi;omega)
  · rintro ⟨hl,hp⟩
    have hlen:a.length=b.length := by change (a.length:Int)=(b.length:Int) at hl;omega
    exact ⟨hlen,fun i hi=>hp i (by change 0≤(i:Int) ∧ (i:Int)<(a.length:Int);omega)⟩

def CountLT (z : Int) (xs : List Int) : Int := ((xs.filter (fun x=>decide (x<z))).length:Int)
theorem count_cons (z x : Int) (xs : List Int) : CountLT z (x::xs)=CountLT z xs+if x<z then 1 else 0 := by
  by_cases h:x<z <;> simp only[CountLT,List.filter_cons,h,decide_true,decide_false,↓reduceIte,Bool.false_eq_true,List.length_cons,Nat.cast_add,Nat.cast_one,Int.add_zero]
theorem count_nonneg (z : Int) (xs : List Int) : 0≤CountLT z xs := Int.natCast_nonneg _
theorem count_perm (z : Int) (a b : List Int) (h:a.Perm b) : CountLT z a=CountLT z b := congrArg Int.ofNat (h.filter _).length_eq
theorem count_match (z : Int) (a b : List Int) (h:Forall2 (·≤·) a b) : CountLT z b≤CountLT z a := by
  induction h with
  | nil => exact le_refl _
  | @cons x y xs ys hh ht ih =>
    rw[count_cons,count_cons]
    split_ifs <;> omega

theorem count_sorted_upper (xs : List Int) (i : Int) (hm:mono_nondec xs) (hi:0≤i ∧ i<Zlength xs) : CountLT (Znth i xs 0) xs≤i := by
  induction xs generalizing i with
  | nil => rw[Zlength_nil] at hi;omega
  | cons x xs ih =>
    rcases (mono_nondec_cons x xs).mp hm with ⟨hx,ht⟩
    rw[Zlength_cons] at hi
    by_cases hz:i=0
    · subst i;rw[Znth0_cons]
      have he:xs.filter (fun y=>decide (y<x))=[] := by
        apply List.filter_eq_nil_iff.mpr;intro y hy
        have hh:=hx.mem hy;simp only[decide_eq_true_eq];omega
      rw[count_cons,if_neg (show ¬x<x by omega),Int.add_zero]
      change ((xs.filter (fun y=>decide (y<x))).length:Int)≤0
      rw[he];exact le_refl _
    · rw[Znth_cons 0 i x xs (by omega),count_cons]
      have hh:=ih (i-1) ht (by omega)
      split_ifs <;> omega

theorem count_sorted_lower (xs : List Int) (i z : Int) (hm:mono_nondec xs) (hi:0≤i ∧ i<Zlength xs) (hz:Znth i xs 0<z) : i+1≤CountLT z xs := by
  induction xs generalizing i with
  | nil => rw[Zlength_nil] at hi;omega
  | cons x xs ih =>
    rcases (mono_nondec_cons x xs).mp hm with ⟨hx,ht⟩
    have hlen:=hi;rw[Zlength_cons] at hlen
    by_cases he:i=0
    · subst i;rw[Znth0_cons] at hz
      rw[count_cons,if_pos hz];have hh:=count_nonneg z xs;omega
    · have hhead:=hm 0 i (by omega) hi.1 hi.2
      rw[Znth0_cons,Znth_cons 0 i x xs (by omega)] at hhead
      rw[Znth_cons 0 i x xs (by omega)] at hz
      have hh:=ih (i-1) ht (by omega) hz
      rw[count_cons,if_pos (by omega)];omega

theorem sorted_matching (a b sa sb : List Int) (hm:Forall2 (·≤·) a b) (ha:a.Perm sa) (hb:b.Perm sb)
    (hsa:mono_nondec sa) (hsb:mono_nondec sb) (i : Int) (hi:0≤i ∧ i<Zlength sa) : Znth i sa 0≤Znth i sb 0 := by
  have hl:= (match_iff a b).mp hm
  have hla:=perm_length a sa ha
  have hlb:=perm_length b sb hb
  by_contra hbad
  have hu:=count_sorted_upper sa i hsa hi
  have hd:=count_sorted_lower sb i (Znth i sa 0) hsb (by omega) (by omega)
  have hc:=count_match (Znth i sa 0) a b hm
  rw[count_perm _ a sa ha,count_perm _ b sb hb] at hc;omega

theorem map_sum_range (s : List Int) (lo hi : Int) (f : Int → Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength s) :
    sum ((sublist lo hi s).map f)=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) (fun i=>f (Znth i s 0)) := by
  rw[SumLib.list_sum_map_as_Z_range_sum 0 f]
  have hlen:Zlength (sublist lo hi s)=hi-lo := ListLib.Zlength_sublist lo hi s hl hh
  rw[hlen]
  have he:SumLib.sum (fun i:Int=>0≤i ∧ i<hi-lo) (fun i=>f (Znth i (sublist lo hi s) 0))=
      SumLib.sum (fun i:Int=>0≤i ∧ i<hi-lo) (fun i=>f (Znth (i+lo) s 0)) := by
    apply SumLib.sum_Z_range_ext;intro i hi';rw[Znth_sublist 0 lo i hi s hl.1 hi']
  rw[he]
  have hs:=SumLib.sum_Z_range_shift 0 (hi-lo) lo (fun i=>f (Znth i s 0))
  rw[Int.zero_add,show hi-lo+lo=hi by omega] at hs;exact hs.symm

theorem cost_range (s : List Int) (m : Int) : MedianRaiseCost s m=
    SumLib.sum (fun i:Int=>Z.div (Zlength s) 2≤i ∧ i<Zlength s) (fun i=>max 0 (m-Znth i s 0)) :=
  map_sum_range s _ _ _ (half_bounds s) (le_refl _)
theorem cost_monotone (s : List Int) (m1 m2 : Int) (h:m1≤m2) : MedianRaiseCost s m1≤MedianRaiseCost s m2 := by
  rw[cost_range,cost_range]
  apply SumLib.sum_Z_range_le;intro i hi
  exact max_le_max_left 0 (by omega)

theorem prefix_init (s : List Int) (m : Int) : MedianCostPrefix s m (Z.div (Zlength s) 2) 0 := by
  unfold MedianCostPrefix
  rw[map_sum_range s _ _ _ ⟨(half_bounds s).1,le_refl _⟩ (half_bounds s).2,SumLib.sum_Z_range_empty _ _ _ (le_refl _)]
theorem prefix_step (s : List Int) (m i need : Int) (hi:Z.div (Zlength s) 2≤i ∧ i<Zlength s) (hlt:Znth i s 0<m) (h:MedianCostPrefix s m i need) :
    MedianCostPrefix s m (i+1) (need+(m-Znth i s 0)) := by
  have hb:=half_bounds s
  unfold MedianCostPrefix at h ⊢
  rw[map_sum_range s _ _ _ (by omega) (by omega)] at h
  rw[map_sum_range s _ _ _ (by omega) (by omega),SumLib.sum_Z_range_extend_right _ _ _ hi.1,←h,max_eq_right (by omega)]
theorem prefix_zero_tail (s : List Int) (m i need : Int) (hm:mono_nondec s) (hi:Z.div (Zlength s) 2≤i ∧ i<Zlength s)
    (hlt:m≤Znth i s 0) (h:MedianCostPrefix s m i need) : need=MedianRaiseCost s m := by
  have hb:=half_bounds s
  unfold MedianCostPrefix at h
  rw[map_sum_range s _ _ _ (by omega) (by omega)] at h
  rw[cost_range,SumLib.sum_Z_range_split _ i _ _ ⟨hi.1,by omega⟩,←h]
  have hz:SumLib.sum (fun j:Int=>i≤j ∧ j<Zlength s) (fun j=>max 0 (m-Znth j s 0))=0 := by
    apply SumLib.sum_Z_range_eq_zero;intro j hj
    have hh:=hm i j (by omega) hj.1 hj.2
    exact max_eq_left (by omega)
  rw[hz,Int.add_zero]

theorem reach_cost (a s : List Int) (k m : Int) (hp:a.Perm s) (hs:mono_nondec s) (hr:ReachMedian a k m) : MedianRaiseCost s m≤k := by
  rcases hr with ⟨b,hbl,hpoint,hbudget,sb,hpb,hsb,hmed⟩
  have hm:Forall2 (·≤·) a b := (match_iff a b).mpr ⟨hbl.symm,hpoint⟩
  have hla:=perm_length a s hp
  have hlb:=perm_length sb b hpb
  have hc:=sorted_matching a b s sb hm hp hpb.symm hs hsb
  have hb:=half_bounds s
  let mid:=Z.div (Zlength s) 2
  have hmeq:m=Znth mid sb 0 := by dsimp only[mid];rw[show Zlength s=Zlength b by omega];exact hmed
  have hcost:MedianRaiseCost s m≤SumLib.sum (fun i:Int=>mid≤i ∧ i<Zlength s) (fun i=>Znth i sb 0-Znth i s 0) := by
    rw[cost_range]
    apply SumLib.sum_Z_range_le;intro i hi
    have hci:=hc i (by omega)
    have hmi:m≤Znth i sb 0 := by rw[hmeq];exact hsb mid i hb.1 hi.1 (by omega)
    exact max_le (by omega) (by omega)
  have hnonneg:0≤SumLib.sum (fun i:Int=>0≤i ∧ i<mid) (fun i=>Znth i sb 0-Znth i s 0) := by
    apply SumLib.sum_nonneg;intro i hi
    have hci:=hc i (by dsimp only[mid] at hi;omega);omega
  have htotal:sum sb-sum s=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength s) (fun i=>Znth i sb 0-Znth i s 0) := by
    rw[SumLib.list_sum_as_Z_range_sum,SumLib.list_sum_as_Z_range_sum,show Zlength sb=Zlength s by omega,SumLib.sum_Z_range_sub]
  rw[SumLib.sum_Z_range_split 0 mid (Zlength s) _ hb] at htotal
  have hba:=sum_perm a s hp
  have hbb:=sum_perm sb b hpb
  omega

theorem perm_transport (a sa target : List Int) (hp:a.Perm sa) (hm:Forall2 (·≤·) a target) :
    ∃ b,target.Perm b ∧ Forall2 (·≤·) sa b := by
  induction hp generalizing target with
  | nil => cases hm;exact ⟨[],List.Perm.nil,Forall2.nil⟩
  | @cons x a sa hp ih =>
    cases hm with
    | @cons _ y _ ys hh ht =>
      obtain ⟨b,hb,hm⟩:=ih ys ht
      exact ⟨y::b,hb.cons y,Forall2.cons hh hm⟩
  | swap x y xs =>
    cases hm with
    | @cons _ a _ rest ha ht => cases ht with
      | @cons _ b _ ys hb ht => exact ⟨b::a::ys,List.Perm.swap b a ys,Forall2.cons hb (Forall2.cons ha ht)⟩
  | trans h1 h2 ih1 ih2 =>
    obtain ⟨b,hb,hm⟩:=ih1 target hm
    obtain ⟨c,hc,hm⟩:=ih2 b hm
    exact ⟨c,hb.trans hc,hm⟩

def Raise (s : List Int) (h m : Int) : List Int := sublist 0 h s++(sublist h (Zlength s) s).map (fun x=>max m x)
theorem split_self (s : List Int) (h : Int) (hh:0≤h ∧ h≤Zlength s) : s=sublist 0 h s++sublist h (Zlength s) s := by
  rw[←sublist_split 0 (Zlength s) h s (by omega) ⟨hh.2,le_refl _⟩,sublist_self s _ rfl]
theorem slice_length (s : List Int) (lo hi : Int) (hl:0≤lo ∧ lo≤hi) (hh:hi≤Zlength s) : Zlength (sublist lo hi s)=hi-lo := ListLib.Zlength_sublist lo hi s hl hh
theorem map_length (s : List Int) (f : Int → Int) : Zlength (s.map f)=Zlength s := congrArg Int.ofNat (List.length_map (f:=f))
theorem raise_length (s : List Int) (h m : Int) (hh:0≤h ∧ h≤Zlength s) : Zlength (Raise s h m)=Zlength s := by
  rw[Raise,Zlength_app,map_length,slice_length s 0 h (by omega) hh.2,slice_length s h (Zlength s) hh (le_refl _)];omega

theorem raise_nth (s : List Int) (h m i : Int) (hh:0≤h ∧ h≤Zlength s) (hi:0≤i ∧ i<Zlength s) :
    Znth i (Raise s h m) 0=if i<h then Znth i s 0 else max m (Znth i s 0) := by
  unfold Raise
  have hl:Zlength (sublist 0 h s)=h := by rw[slice_length s 0 h (by omega) hh.2];omega
  have ht:=slice_length s h (Zlength s) hh (le_refl _)
  by_cases hc:i<h
  · rw[if_pos hc]
    have he:Znth i (sublist 0 h s++(sublist h (Zlength s) s).map (fun x=>max m x)) 0=Znth i (sublist 0 h s) 0 :=
      ListLib.app_Znth1 0 _ _ i (show 0≤i ∧ i<Zlength (sublist 0 h s) by omega)
    rw[he]
    exact ListLib.Znth_sublist0 0 i h s (by omega)
  · rw[if_neg hc,app_Znth2 0 _ _ i (by omega),hl]
    have he:Znth (i-h) ((sublist h (Zlength s) s).map (fun x=>max m x)) 0=max m (Znth (i-h) (sublist h (Zlength s) s) 0) :=
      ListLib.Znth_map _ _ _ 0 0 (show 0≤i-h ∧ i-h<Zlength (sublist h (Zlength s) s) by omega)
    rw[he,Znth_sublist 0 h (i-h) (Zlength s) s hh.1 (by omega),show i-h+h=i by omega]

theorem raise_mono (s : List Int) (h m : Int) (hs:mono_nondec s) (hh:0≤h ∧ h<Zlength s) (hm:Znth h s 0≤m) : mono_nondec (Raise s h m) := by
  intro i j hi hij hj
  rw[raise_length s h m (by omega)] at hj
  rw[raise_nth s h m i (by omega) (by omega),raise_nth s h m j (by omega) (by omega)]
  have hsij:=hs i j hi hij hj
  split_ifs with hi' hj'
  · exact hsij
  · have hsi:=hs i h hi (by omega) hh.2
    exact le_trans (by omega) (le_max_left m (Znth j s 0))
  · omega
  · exact max_le_max_left m hsij

theorem raise_match (s : List Int) (h m : Int) (hh:0≤h ∧ h≤Zlength s) : Forall2 (·≤·) s (Raise s h m) := by
  apply (match_iff _ _).mpr
  refine ⟨(raise_length s h m hh).symm,?_⟩
  intro i hi;rw[raise_nth s h m i hh hi]
  split_ifs
  · exact le_refl _
  · exact le_max_right _ _
theorem raise_difference (xs : List Int) (m : Int) : sum (xs.map (fun x=>max m x))-sum xs=sum (xs.map (fun x=>max 0 (m-x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (max m x+sum (xs.map (fun x=>max m x)))-(x+sum xs)=max 0 (m-x)+sum (xs.map (fun x=>max 0 (m-x)))
    by_cases hx:m≤x
    · rw[max_eq_right hx,max_eq_left (show m-x≤0 by omega)];omega
    · rw[max_eq_left (show x≤m by omega),max_eq_right (show 0≤m-x by omega)];omega

theorem cost_reaches (a s : List Int) (k m : Int) (hp:a.Perm s) (hs:mono_nondec s) (hh:0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2<Zlength s)
    (hm:Znth (Z.div (Zlength s) 2) s 0≤m) (hc:MedianRaiseCost s m≤k) : ReachMedian a k m := by
  let h:=Z.div (Zlength s) 2
  obtain ⟨b,hb,hmatch⟩:=perm_transport s a (Raise s h m) hp.symm (raise_match s h m (by omega))
  have hlen:Zlength b=Zlength a := ((match_iff a b).mp hmatch).1.symm
  have hla:=perm_length a s hp
  refine ⟨b,hlen,((match_iff a b).mp hmatch).2,?_,Raise s h m,hb,raise_mono s h m hs hh hm,?_⟩
  · have hsum:=sum_perm (Raise s h m) b hb
    have ha:=sum_perm a s hp
    have hsplit:sum s=sum (sublist 0 h s)+sum (sublist h (Zlength s) s) := by
      exact (congrArg sum (split_self s h (by omega))).trans (sum_app _ _)
    have hr:sum (Raise s h m)=sum (sublist 0 h s)+sum ((sublist h (Zlength s) s).map (fun x=>max m x)) := sum_app _ _
    have hd:=raise_difference (sublist h (Zlength s) s) m
    change sum ((sublist h (Zlength s) s).map (fun x=>max 0 (m-x)))≤k at hc
    omega
  · rw[hlen,hla,raise_nth s h m h (by omega) hh,if_neg (lt_irrefl _),max_eq_left hm]

theorem reach_original (a s : List Int) (k : Int) (hp:a.Perm s) (hs:mono_nondec s) (hk:0≤k) : ReachMedian a k (Znth (Z.div (Zlength s) 2) s 0) := by
  refine ⟨a,rfl,fun i hi=>le_refl _,by omega,s,hp.symm,hs,?_⟩
  rw[perm_length a s hp]
theorem reach_above_original (a s : List Int) (k m : Int) (hp:a.Perm s) (hs:mono_nondec s)
    (hh:0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2<Zlength s) (hr:ReachMedian a k m) : Znth (Z.div (Zlength s) 2) s 0≤m := by
  rcases hr with ⟨b,hl,hpt,hbudget,sb,hpb,hsb,hm⟩
  have hmatch:Forall2 (·≤·) a b := (match_iff a b).mpr ⟨hl.symm,hpt⟩
  have hc:=sorted_matching a b s sb hmatch hp hpb.symm hs hsb _ hh
  have hla:=perm_length a s hp
  rw[hm,show Zlength b=Zlength s by omega];exact hc

theorem cost_above_upper (s : List Int) (m : Int) (hh:0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2<Zlength s)
    (hu:∀ i,0≤i ∧ i<Zlength s → Znth i s 0≤1000000000) (hm:2000000000<m) : 1000000000<MedianRaiseCost s m := by
  rw[cost_range,SumLib.sum_Z_range_cons _ _ _ hh.2]
  have hn:0≤SumLib.sum (fun i:Int=>Z.div (Zlength s) 2+1≤i ∧ i<Zlength s) (fun i=>max 0 (m-Znth i s 0)) := by
    apply SumLib.sum_nonneg;intro i hi;exact le_max_left _ _
  have hb:=hu _ hh
  rw[max_eq_right (show 0≤m-Znth (Z.div (Zlength s) 2) s 0 by omega)];omega

theorem search_initial (a s : List Int) (k : Int) (hp:a.Perm s) (hs:mono_nondec s) (hh:0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2<Zlength s)
    (hk:0≤k ∧ k≤1000000000) (hu:∀ i,0≤i ∧ i<Zlength s → Znth i s 0≤1000000000) :
    MedianSearchBounds a k (Znth (Z.div (Zlength s) 2) s 0) 2000000000 := by
  refine ⟨reach_original a s k hp hs hk.1,?_⟩
  intro m hm hr
  have hc:=reach_cost a s k m hp hs hr
  have hu:=cost_above_upper s m hh hu hm;omega

theorem search_yes (a s : List Int) (k lo hi m : Int) (hp:a.Perm s) (hs:mono_nondec s) (hh:0≤Z.div (Zlength s) 2 ∧ Z.div (Zlength s) 2<Zlength s)
    (h:MedianSearchBounds a k lo hi) (hm:lo≤m) (hc:MedianRaiseCost s m≤k) : MedianSearchBounds a k m hi := by
  have hlo:=reach_above_original a s k lo hp hs hh h.1
  exact ⟨cost_reaches a s k m hp hs hh (by omega) hc,h.2⟩
theorem search_no (a s : List Int) (k lo hi m : Int) (hp:a.Perm s) (hs:mono_nondec s) (h:MedianSearchBounds a k lo hi)
    (hc:k<MedianRaiseCost s m) : MedianSearchBounds a k lo (m-1) := by
  refine ⟨h.1,?_⟩;intro c hcm hr
  have hcost:=reach_cost a s k c hp hs hr
  have hmono:=cost_monotone s m c (by omega);omega
theorem search_complete (a : List Int) (k lo hi : Int) (h:MedianSearchBounds a k lo hi) (he:hi≤lo) : Spec k a lo := by
  refine ⟨lo,⟨h.1,?_⟩,rfl⟩
  intro m hm;change m≤lo
  by_contra hc;exact h.2 m (by omega) hm

theorem sorted_bounds (a s : List Int) (n lo hi : Int) (hp:a.Perm s) (hn:n=Zlength a)
    (h:∀ i,0≤i ∧ i<n → lo≤Znth i a 0 ∧ Znth i a 0≤hi) : Zlength s=n ∧ ∀ i,0≤i ∧ i<n → lo≤Znth i s 0 ∧ Znth i s 0≤hi := by
  have hl:=perm_length a s hp
  refine ⟨by omega,?_⟩
  have ha:Forall (fun x=>lo≤x ∧ x≤hi) a := (Forall_Znth _ 0 a).mpr (fun i hi=>h i (by omega))
  have hs:=ha.perm hp
  intro i hi;exact (Forall_Znth _ 0 s).mp hs i (by omega)

theorem midpoint_bounds (lo hi : Int) (h:lo<hi) : lo<lo+Z.quot (hi-lo+1) 2 ∧ lo+Z.quot (hi-lo+1) 2≤hi := by
  rw[quot_half _ (by omega),half_eq];omega
end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P036_1201C_maximum_median_lib
