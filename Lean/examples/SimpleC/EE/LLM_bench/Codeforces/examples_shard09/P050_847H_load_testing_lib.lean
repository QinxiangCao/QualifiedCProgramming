import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import MaxMinLib.Interface
import SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib
open AUXLib MaxMinLib
namespace LNDS
export SimpleC.EE.LLM_bench.Algorithms.longest_nondecreasing_subsequence.longest_nondecreasing_subsequence_lib (snoc_length snoc_old snoc_last slice_length prefix_read)
end LNDS
noncomputable def sum_range (lo hi:Int) (f:Int→Int) : Int := SumLib.sum (fun k=>lo≤k ∧ k<hi+1) f
def Mountain (a:List Int) : Prop := ∃peak,0≤peak ∧ peak<Zlength a ∧
  (∀i,0≤i ∧ i<peak→Znth i a 0<Znth (i+1) a 0) ∧
  (∀i,peak≤i ∧ i<Zlength a-1→Znth i a 0>Znth (i+1) a 0)
def AddedLoad (a:List Int) (cost:Int) : Prop := ∃b,Zlength b=Zlength a ∧
  (∀i,0≤i ∧ i<Zlength a→Znth i a 0≤Znth i b 0) ∧ Mountain b ∧ cost=b.foldr (·+·) 0-a.foldr (·+·) 0
def Pre (_a:List Int) : Prop := True
def Spec (a:List Int) (out:Int) : Prop := min_value_of_subset (·≤·) (AddedLoad a) id out
def LeftProfilePrefix (a p:List Int) : Prop :=
  (1≤Zlength p ∧ Zlength p≤Zlength a) ∧
  (∀i,0≤i ∧ i<Zlength p→Znth i a 0≤Znth i p 0) ∧
  (∀i,0≤i ∧ i<Zlength p-1→Znth i p 0<Znth (i+1) p 0) ∧
  ∀q,Zlength q=Zlength p→(∀i,0≤i ∧ i<Zlength q→Znth i a 0≤Znth i q 0)→
    (∀i,0≤i ∧ i<Zlength q-1→Znth i q 0<Znth (i+1) q 0)→
    ∀i,0≤i ∧ i<Zlength p→Znth i p 0≤Znth i q 0
def RightProfileSuffix (a p:List Int) : Prop :=
  (1≤Zlength p ∧ Zlength p≤Zlength a) ∧
  (∀j,0≤j ∧ j<Zlength p→Znth (Zlength a-Zlength p+j) a 0≤Znth j p 0) ∧
  (∀j,0≤j ∧ j<Zlength p-1→Znth j p 0>Znth (j+1) p 0) ∧
  ∀q,Zlength q=Zlength p→(∀j,0≤j ∧ j<Zlength q→Znth (Zlength a-Zlength q+j) a 0≤Znth j q 0)→
    (∀j,0≤j ∧ j<Zlength q-1→Znth j q 0>Znth (j+1) q 0)→
    ∀j,0≤j ∧ j<Zlength p→Znth j p 0≤Znth j q 0
noncomputable def PrefixCosts (a inc pre:List Int) : Prop :=
  Zlength pre=Zlength inc ∧ Zlength inc≤Zlength a ∧
  ∀i,0≤i ∧ i<Zlength pre→Znth i pre 0=sum_range 0 i (fun k=>Znth k inc 0-Znth k a 0)
noncomputable def SuffixCosts (a dec suf:List Int) : Prop :=
  Zlength suf=Zlength dec ∧ Zlength dec≤Zlength a ∧
  ∀j,0≤j ∧ j<Zlength suf→Znth j suf 0=sum_range j (Zlength suf-1) (fun k=>Znth k dec 0-Znth (Zlength a-Zlength suf+k) a 0)
def PeakCostValue (a inc dec pre suf:List Int) (i:Int) : Int :=
  Znth i pre 0+Znth i suf 0-(Znth i inc 0-Znth i a 0)-(Znth i dec 0-Znth i a 0)+(max (Znth i inc 0) (Znth i dec 0)-Znth i a 0)
def BestPeakPrefix (a inc dec pre suf:List Int) (upto best:Int) : Prop :=
  (upto=0 ∧ best= -1) ∨ (0<upto ∧ upto≤Zlength a ∧ ∃peak,0≤peak ∧ peak<upto ∧
    best=PeakCostValue a inc dec pre suf peak ∧ ∀j,0≤j ∧ j<upto→best≤PeakCostValue a inc dec pre suf j)
noncomputable def PartialPrefixCosts (a inc pre:List Int) : Prop :=
  Zlength pre≤Zlength inc ∧ Zlength inc≤Zlength a ∧
  ∀i,0≤i ∧ i<Zlength pre→Znth i pre 0=sum_range 0 i (fun k=>Znth k inc 0-Znth k a 0)
noncomputable def PartialSuffixCosts (a dec suf:List Int) : Prop :=
  Zlength suf≤Zlength dec ∧ Zlength dec≤Zlength a ∧
  ∀j,0≤j ∧ j<Zlength suf→Znth j suf 0=sum_range j (Zlength suf-1)
    (fun k=>Znth (Zlength dec-Zlength suf+k) dec 0-Znth (Zlength a-Zlength suf+k) a 0)

theorem left_single (a:List Int) (ha:1≤Zlength a) : LeftProfilePrefix a [Znth 0 a 0] := by
  have hl:Zlength ([Znth 0 a 0]:List Int)=1 := rfl
  refine ⟨⟨by omega,by omega⟩,?_,?_,?_⟩
  · intro i hi;have he:i=0 := by omega
    subst i;rw[Znth0_cons]
  · intro i hi;omega
  · intro q hq hdom hinc i hi
    have he:i=0 := by omega
    subst i;rw[Znth0_cons];exact hdom 0 (by omega)

theorem left_step (a p:List Int) (i x:Int) (hp:LeftProfilePrefix a p) (hl:Zlength p=i)
    (hi:1≤i ∧ i<Zlength a) (hx:x=max (Znth i a 0) (Znth (i-1) p 0+1)) : LeftProfilePrefix a (p++[x]) := by
  have hlen:Zlength (p++[x])=i+1 := by rw[LNDS.snoc_length,hl]
  have hx1:Znth i a 0≤x := by rw[hx];exact le_max_left _ _
  have hx2:Znth (i-1) p 0+1≤x := by rw[hx];exact le_max_right _ _
  refine ⟨⟨by omega,by omega⟩,?_,?_,?_⟩
  · intro j hj
    by_cases he:j=i
    · rw[he,←hl,LNDS.snoc_last];rw[hl];exact hx1
    · rw[LNDS.snoc_old p x j (by omega)];exact hp.2.1 j (by omega)
  · intro j hj
    by_cases he:j=i-1
    · rw[he,show i-1+1=i by omega,←hl,LNDS.snoc_last,LNDS.snoc_old p x (Zlength p-1) (by omega)]
      rw[hl];omega
    · rw[LNDS.snoc_old p x j (by omega),LNDS.snoc_old p x (j+1) (by omega)]
      exact hp.2.2.1 j (by omega)
  · intro q hq hd ho j hj
    have hsub:Zlength (sublist 0 i q)=Zlength p := by have hh:=LNDS.slice_length q 0 i (by omega) (by omega);omega
    have hdsub:∀k,0≤k ∧ k<Zlength (sublist 0 i q)→Znth k a 0≤Znth k (sublist 0 i q) 0 := by
      intro k hk;rw[LNDS.prefix_read q i k (by omega)];exact hd k (by omega)
    have hosub:∀k,0≤k ∧ k<Zlength (sublist 0 i q)-1→Znth k (sublist 0 i q) 0<Znth (k+1) (sublist 0 i q) 0 := by
      intro k hk;rw[LNDS.prefix_read q i k (by omega),LNDS.prefix_read q i (k+1) (by omega)];exact ho k (by omega)
    have hm:=hp.2.2.2 (sublist 0 i q) hsub hdsub hosub
    by_cases he:j=i
    · subst j;rw[←hl,LNDS.snoc_last,hl,hx]
      apply _root_.max_le
      · exact hd i (by omega)
      · have hh:=hm (i-1) (by omega)
        rw[LNDS.prefix_read q i (i-1) (by omega)] at hh
        have hh':=ho (i-1) (by omega)
        rw[show i-1+1=i by omega] at hh';omega
    · rw[LNDS.snoc_old p x j (by omega)]
      have hh:=hm j (by omega)
      rw[LNDS.prefix_read q i j (by omega)] at hh;exact hh

theorem cons_old (p:List Int) (x j:Int) (hj:0<j) : Znth j (x::p) 0=Znth (j-1) p 0 := Znth_cons 0 j x p hj

theorem right_single (a:List Int) (ha:1≤Zlength a) : RightProfileSuffix a [Znth (Zlength a-1) a 0] := by
  have hl:Zlength ([Znth (Zlength a-1) a 0]:List Int)=1 := rfl
  refine ⟨⟨by omega,by omega⟩,?_,?_,?_⟩
  · intro j hj;have he:j=0 := by omega
    subst j;rw[hl,Int.add_zero,Znth0_cons]
  · intro j hj;omega
  · intro q hq hd ho j hj
    have he:j=0 := by omega
    subst j;rw[Znth0_cons]
    have hh:=hd 0 (by omega)
    rw[hq,hl,Int.add_zero] at hh;exact hh

theorem right_step (a p:List Int) (x:Int) (hp:RightProfileSuffix a p) (hi:Zlength p<Zlength a)
    (hx:x=max (Znth (Zlength a-Zlength p-1) a 0) (Znth 0 p 0+1)) : RightProfileSuffix a (x::p) := by
  have hlen:Zlength (x::p)=Zlength p+1 := Zlength_cons x p
  have hlo:=hp.1.1
  have hx1:Znth (Zlength a-Zlength p-1) a 0≤x := by rw[hx];exact le_max_left _ _
  have hx2:Znth 0 p 0+1≤x := by rw[hx];exact le_max_right _ _
  refine ⟨⟨by omega,by omega⟩,?_,?_,?_⟩
  · intro j hj
    by_cases he:j=0
    · subst j;rw[Znth0_cons,hlen,show Zlength a-(Zlength p+1)+0=Zlength a-Zlength p-1 by omega];exact hx1
    · rw[cons_old p x j (by omega)]
      have hh:=hp.2.1 (j-1) (by omega)
      rw[hlen,show Zlength a-(Zlength p+1)+j=Zlength a-Zlength p+(j-1) by omega];exact hh
  · intro j hj
    by_cases he:j=0
    · subst j;rw[Znth0_cons,Int.zero_add,cons_old p x 1 (by omega)];norm_num only at *;omega
    · rw[cons_old p x j (by omega),cons_old p x (j+1) (by omega)]
      have hh:=hp.2.2.1 (j-1) (by omega)
      simpa only[Int.sub_add_cancel,Int.add_sub_cancel] using hh
  · intro q hq hd ho j hj
    have hs:Zlength (sublist 1 (Zlength q) q)=Zlength p := by have hh:=LNDS.slice_length q 1 (Zlength q) (by omega) (by omega);omega
    have hdsub:∀k,0≤k ∧ k<Zlength (sublist 1 (Zlength q) q)→
        Znth (Zlength a-Zlength (sublist 1 (Zlength q) q)+k) a 0≤Znth k (sublist 1 (Zlength q) q) 0 := by
      intro k hk
      rw[Znth_sublist 0 1 k (Zlength q) q (by omega) (by omega),hs]
      have hh:=hd (k+1) (by omega)
      rw[hq,hlen,show Zlength a-(Zlength p+1)+(k+1)=Zlength a-Zlength p+k by omega] at hh
      exact hh
    have hosub:∀k,0≤k ∧ k<Zlength (sublist 1 (Zlength q) q)-1→
        Znth k (sublist 1 (Zlength q) q) 0>Znth (k+1) (sublist 1 (Zlength q) q) 0 := by
      intro k hk
      rw[Znth_sublist 0 1 k (Zlength q) q (by omega) (by omega),Znth_sublist 0 1 (k+1) (Zlength q) q (by omega) (by omega)]
      exact ho (k+1) (by omega)
    have hm:=hp.2.2.2 _ hs hdsub hosub
    by_cases he:j=0
    · subst j;rw[Znth0_cons,hx]
      apply _root_.max_le
      · have hh:=hd 0 (by omega)
        rw[hq,hlen,show Zlength a-(Zlength p+1)+0=Zlength a-Zlength p-1 by omega] at hh;exact hh
      · have hh:=hm 0 (by omega)
        rw[Znth_sublist 0 1 0 (Zlength q) q (by omega) (by omega)] at hh
        have hh':=ho 0 (by omega)
        norm_num only at hh hh';omega
    · rw[cons_old p x j (by omega)]
      have hh:=hm (j-1) (by omega)
      rw[Znth_sublist 0 1 (j-1) (Zlength q) q (by omega) (by omega),Int.sub_add_cancel] at hh
      exact hh

theorem range_length (low : Int) (n : Nat) : Zlength (SumLib.Zrange_aux low n)=n := by
  induction n generalizing low with
  | zero => rfl
  | succ n ih => simp only [SumLib.Zrange_aux,Zlength_cons,ih,Int.natCast_add,Int.natCast_one]
theorem range_nth (n : Nat) (low i : Int) (hi : 0≤i ∧ i<n) : Znth i (SumLib.Zrange_aux low n) 0=low+i := by
  induction n generalizing low i with
  | zero => omega
  | succ n ih =>
    rw [SumLib.Zrange_aux]
    by_cases hz : i=0
    · subst i;rw [Znth0_cons,Int.add_zero]
    · rw [Znth_cons 0 i low (SumLib.Zrange_aux (low+1) n) (by omega),ih (low+1) (i-1) (by omega)]
      omega
theorem range_len (n : Int) (hn : 0≤n) : Zlength (SumLib.Zrange 0 n)=n := by
  unfold SumLib.Zrange
  rw [range_length]
  omega
theorem range_at (n i : Int) (hi : 0≤i ∧ i<n) : Znth i (SumLib.Zrange 0 n) 0=i := by
  unfold SumLib.Zrange
  rw [range_nth _ 0 i (by omega),Int.zero_add]


def tabulate (n:Int) (f:Int→Int) : List Int := (SumLib.Zrange 0 n).map f

theorem tab_len (n:Int) (f:Int→Int) (hn:0≤n) : Zlength (tabulate n f)=n := by
  have h:Zlength (tabulate n f)=Zlength (SumLib.Zrange 0 n) := ListLib.Zlength_map f _
  rw[h,range_len n hn]

theorem tab_read (n:Int) (f:Int→Int) (i:Int) (hi:0≤i ∧ i<n) : Znth i (tabulate n f) 0=f i := by
  have h:Znth i (tabulate n f) 0=f (Znth i (SumLib.Zrange 0 n) 0) :=
    ListLib.Znth_map f _ i 0 0 (by change 0≤i ∧ i<Zlength (SumLib.Zrange 0 n);rw[range_len n (by omega)];exact hi)
  rw[h,range_at n i hi]

theorem left_below (a p b:List Int) (peak:Int) (hp:LeftProfilePrefix a p)
    (hl:Zlength p=Zlength a) (hb:Zlength b=Zlength a) (hk:0≤peak ∧ peak<Zlength a)
    (hd:∀i,0≤i ∧ i<Zlength a→Znth i a 0≤Znth i b 0)
    (ho:∀i,0≤i ∧ i<peak→Znth i b 0<Znth (i+1) b 0) :
    ∀i,0≤i ∧ i≤peak→Znth i p 0≤Znth i b 0 := by
  let delta:=max 0 (Znth peak b 0-Znth peak p 0)
  have hd0:0≤delta := le_max_left _ _
  have hdp:Znth peak b 0-Znth peak p 0≤delta := le_max_right _ _
  let f:=fun k=>if k≤peak then Znth k b 0 else Znth k p 0+delta
  let q:=tabulate (Zlength a) f
  have hq:Zlength q=Zlength p := (tab_len _ _ (Zlength_nonneg a)).trans hl.symm
  have hqd:∀k,0≤k ∧ k<Zlength q→Znth k a 0≤Znth k q 0 := by
    intro k hk'
    rw[tab_read _ f k (by omega)]
    dsimp only[f]
    split_ifs with he
    · exact hd k (by omega)
    · have hh:=hp.2.1 k (by omega);omega
  have hqo:∀k,0≤k ∧ k<Zlength q-1→Znth k q 0<Znth (k+1) q 0 := by
    intro k hk'
    rw[tab_read _ f k (by omega),tab_read _ f (k+1) (by omega)]
    dsimp only[f]
    have hpo:=hp.2.2.1 k (by omega)
    split_ifs with h1 h2 h2
    · exact ho k (by omega)
    · have he:k=peak := by omega
      subst k;omega
    · omega
    · omega
  intro i hi
  have hm:=hp.2.2.2 q hq hqd hqo i (by omega)
  rw[tab_read _ f i (by omega)] at hm
  simpa only[f,if_pos hi.2] using hm

theorem right_below (a p b:List Int) (peak:Int) (hp:RightProfileSuffix a p)
    (hl:Zlength p=Zlength a) (hb:Zlength b=Zlength a) (hk:0≤peak ∧ peak<Zlength a)
    (hd:∀i,0≤i ∧ i<Zlength a→Znth i a 0≤Znth i b 0)
    (ho:∀i,peak≤i ∧ i<Zlength a-1→Znth i b 0>Znth (i+1) b 0) :
    ∀i,peak≤i ∧ i<Zlength a→Znth i p 0≤Znth i b 0 := by
  let delta:=max 0 (Znth peak b 0-Znth peak p 0)
  have hd0:0≤delta := le_max_left _ _
  have hdp:Znth peak b 0-Znth peak p 0≤delta := le_max_right _ _
  let f:=fun k=>if peak≤k then Znth k b 0 else Znth k p 0+delta
  let q:=tabulate (Zlength a) f
  have hq:Zlength q=Zlength p := (tab_len _ _ (Zlength_nonneg a)).trans hl.symm
  have hqd:∀k,0≤k ∧ k<Zlength q→Znth (Zlength a-Zlength q+k) a 0≤Znth k q 0 := by
    intro k hk'
    rw[hq,hl,Int.sub_self,Int.zero_add,tab_read _ f k (by omega)]
    dsimp only[f]
    split_ifs with he
    · exact hd k (by omega)
    · have hh:=hp.2.1 k (by omega)
      rw[hl,Int.sub_self,Int.zero_add] at hh;omega
  have hqo:∀k,0≤k ∧ k<Zlength q-1→Znth k q 0>Znth (k+1) q 0 := by
    intro k hk'
    rw[tab_read _ f k (by omega),tab_read _ f (k+1) (by omega)]
    dsimp only[f]
    have hpo:=hp.2.2.1 k (by omega)
    split_ifs with h1 h2 h2
    · exact ho k (by omega)
    · omega
    · have he:k+1=peak := by omega
      rw[he] at hpo ⊢;omega
    · omega
  intro i hi
  have hm:=hp.2.2.2 q hq hqd hqo i (by omega)
  rw[tab_read _ f i (by omega)] at hm
  simpa only[f,if_pos hi.1] using hm

def peakValue (inc dec:List Int) (peak j:Int) : Int :=
  if j<peak then Znth j inc 0 else if j=peak then max (Znth j inc 0) (Znth j dec 0) else Znth j dec 0

theorem peak_mountain (a inc dec:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a)
    (hp:LeftProfilePrefix a inc) (hq:RightProfileSuffix a dec) (hk:0≤peak ∧ peak<Zlength a) :
    let b:=tabulate (Zlength a) (peakValue inc dec peak)
    Zlength b=Zlength a ∧ (∀j,0≤j ∧ j<Zlength a→Znth j a 0≤Znth j b 0) ∧ Mountain b := by
  dsimp only
  have hlen:=tab_len (Zlength a) (peakValue inc dec peak) (Zlength_nonneg a)
  refine ⟨hlen,?_,peak,hk.1,by omega,?_,?_⟩
  · intro j hj
    rw[tab_read _ _ j hj]
    unfold peakValue
    split_ifs with h1 h2
    · exact hp.2.1 j (by omega)
    · exact (hp.2.1 j (by omega)).trans (le_max_left _ _)
    · have hh:=hq.2.1 j (by omega)
      simpa only[hr,Int.sub_self,Int.zero_add] using hh
  · intro j hj
    rw[tab_read _ _ j (by omega),tab_read _ _ (j+1) (by omega)]
    unfold peakValue
    rw[if_pos hj.2]
    have hh:=hp.2.2.1 j (by omega)
    by_cases he:j+1=peak
    · rw[if_neg (by omega),if_pos he]
      exact lt_of_lt_of_le hh (le_max_left _ _)
    · rw[if_pos (by omega)];exact hh
  · intro j hj
    rw[tab_read _ _ j (by omega),tab_read _ _ (j+1) (by omega)]
    unfold peakValue
    rw[if_neg (by omega : ¬j<peak),if_neg (by omega : ¬j+1<peak),if_neg (by omega : j+1≠peak)]
    have hh:=hq.2.2.1 j (by omega)
    by_cases he:j=peak
    · rw[if_pos he];exact lt_of_lt_of_le hh (le_max_right _ _)
    · rw[if_neg he];exact hh

theorem peak_below (a inc dec b:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a) (hb:Zlength b=Zlength a)
    (hp:LeftProfilePrefix a inc) (hq:RightProfileSuffix a dec) (hk:0≤peak ∧ peak<Zlength a)
    (hd:∀i,0≤i ∧ i<Zlength a→Znth i a 0≤Znth i b 0)
    (hup:∀i,0≤i ∧ i<peak→Znth i b 0<Znth (i+1) b 0)
    (hdown:∀i,peak≤i ∧ i<Zlength a-1→Znth i b 0>Znth (i+1) b 0) :
    ∀j,0≤j ∧ j<Zlength a→peakValue inc dec peak j≤Znth j b 0 := by
  have hlb:=left_below a inc b peak hp hl hb hk hd hup
  have hrb:=right_below a dec b peak hq hr hb hk hd hdown
  intro j hj
  unfold peakValue
  split_ifs with h1 h2
  · exact hlb j (by omega)
  · exact _root_.max_le (hlb j (by omega)) (hrb j (by omega))
  · exact hrb j (by omega)


theorem fold_as_sum (xs:List Int) : xs.foldr (·+·) 0=SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength xs) (fun i=>Znth i xs 0) := by
  induction xs with
  | nil => rw[Zlength_nil,SumLib.sum_Z_range_empty 0 0 _ (by omega)];rfl
  | cons x xs ih =>
    have he:=SumLib.sum_Z_range_Znth_cons 0 x xs id
    change SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength (x::xs)) (fun i=>Znth i (x::xs) 0)=
      x+SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength xs) (fun i=>Znth i xs 0) at he
    rw[he,List.foldr_cons,ih]

theorem fold_difference (a b:List Int) (hl:Zlength b=Zlength a) :
    b.foldr (·+·) 0-a.foldr (·+·) 0=
    SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength a) (fun i=>Znth i b 0-Znth i a 0) := by
  rw[fold_as_sum,fold_as_sum,hl,SumLib.sum_Z_range_sub]

theorem cost_ranges (a inc dec pre suf:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a)
    (hp:PrefixCosts a inc pre) (hq:SuffixCosts a dec suf) (hk:0≤peak ∧ peak<Zlength a) :
    PeakCostValue a inc dec pre suf peak=
    SumLib.sum (fun j:Int=>0≤j ∧ j<peak) (fun j=>Znth j inc 0-Znth j a 0)+
    (max (Znth peak inc 0) (Znth peak dec 0)-Znth peak a 0)+
    SumLib.sum (fun j:Int=>peak+1≤j ∧ j<Zlength a) (fun j=>Znth j dec 0-Znth j a 0) := by
  have hpre:=hp.2.2 peak (by rw[hp.1,hl];exact hk)
  have hsuf:=hq.2.2 peak (by rw[hq.1,hr];exact hk)
  unfold sum_range at hpre hsuf
  rw[hq.1,hr,Int.sub_self,Int.sub_add_cancel] at hsuf
  simp only[Int.zero_add] at hsuf
  rw[SumLib.sum_Z_range_extend_right 0 peak _ hk.1] at hpre
  rw[SumLib.sum_Z_range_cons peak (Zlength a) _ hk.2] at hsuf
  unfold PeakCostValue
  rw[hpre,hsuf]
  omega

theorem peak_cost_sum (a inc dec pre suf:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a)
    (hp:PrefixCosts a inc pre) (hq:SuffixCosts a dec suf) (hk:0≤peak ∧ peak<Zlength a) :
    PeakCostValue a inc dec pre suf peak=
    SumLib.sum (fun j:Int=>0≤j ∧ j<Zlength a) (fun j=>peakValue inc dec peak j-Znth j a 0) := by
  rw[cost_ranges a inc dec pre suf peak hl hr hp hq hk,
    SumLib.sum_Z_range_split 0 peak (Zlength a) _ (by omega),
    SumLib.sum_Z_range_cons peak (Zlength a) _ hk.2]
  have hleft:SumLib.sum (fun j:Int=>0≤j ∧ j<peak) (fun j=>peakValue inc dec peak j-Znth j a 0)=
      SumLib.sum (fun j:Int=>0≤j ∧ j<peak) (fun j=>Znth j inc 0-Znth j a 0) := by
    apply SumLib.sum_Z_range_ext
    intro j hj;rw[peakValue,if_pos hj.2]
  have hright:SumLib.sum (fun j:Int=>peak+1≤j ∧ j<Zlength a) (fun j=>peakValue inc dec peak j-Znth j a 0)=
      SumLib.sum (fun j:Int=>peak+1≤j ∧ j<Zlength a) (fun j=>Znth j dec 0-Znth j a 0) := by
    apply SumLib.sum_Z_range_ext
    intro j hj;rw[peakValue,if_neg (by omega),if_neg (by omega)]
  rw[hleft,hright,peakValue,if_neg (by omega : ¬peak<peak),if_pos rfl]
  omega

theorem peak_attainable (a inc dec pre suf:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a)
    (hinc:LeftProfilePrefix a inc) (hdec:RightProfileSuffix a dec)
    (hp:PrefixCosts a inc pre) (hq:SuffixCosts a dec suf) (hk:0≤peak ∧ peak<Zlength a) :
    AddedLoad a (PeakCostValue a inc dec pre suf peak) := by
  let b:=tabulate (Zlength a) (peakValue inc dec peak)
  have hm:=peak_mountain a inc dec peak hl hr hinc hdec hk
  refine ⟨b,hm.1,hm.2.1,hm.2.2,?_⟩
  rw[fold_difference a b hm.1,peak_cost_sum a inc dec pre suf peak hl hr hp hq hk]
  apply SumLib.sum_Z_range_ext
  intro j hj;rw[tab_read _ _ j hj]

theorem mountain_lower (a inc dec pre suf b:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a) (hb:Zlength b=Zlength a)
    (hinc:LeftProfilePrefix a inc) (hdec:RightProfileSuffix a dec)
    (hp:PrefixCosts a inc pre) (hq:SuffixCosts a dec suf) (hk:0≤peak ∧ peak<Zlength a)
    (hd:∀i,0≤i ∧ i<Zlength a→Znth i a 0≤Znth i b 0)
    (hup:∀i,0≤i ∧ i<peak→Znth i b 0<Znth (i+1) b 0)
    (hdown:∀i,peak≤i ∧ i<Zlength a-1→Znth i b 0>Znth (i+1) b 0) :
    PeakCostValue a inc dec pre suf peak≤b.foldr (·+·) 0-a.foldr (·+·) 0 := by
  rw[fold_difference a b hb,peak_cost_sum a inc dec pre suf peak hl hr hp hq hk]
  apply SumLib.sum_Z_range_le
  intro j hj
  have hh:=peak_below a inc dec b peak hl hr hb hinc hdec hk hd hup hdown j hj
  omega

theorem best_result (a inc dec pre suf:List Int) (best:Int) (ha:0<Zlength a)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a)
    (hinc:LeftProfilePrefix a inc) (hdec:RightProfileSuffix a dec)
    (hp:PrefixCosts a inc pre) (hq:SuffixCosts a dec suf)
    (hbest:BestPeakPrefix a inc dec pre suf (Zlength a) best) : Spec a best := by
  rcases hbest with he|⟨hn,hu,k,hk0,hk,he,hmin⟩
  · omega
  refine ⟨best,⟨?_,?_⟩,rfl⟩
  · rw[he];exact peak_attainable a inc dec pre suf k hl hr hinc hdec hp hq ⟨hk0,hk⟩
  · rintro c ⟨b,hb,hd,hm,hc⟩
    obtain ⟨j,hj0,hj,hup,hdown⟩:=hm
    have hm:=hmin j (by omega)
    have hlo:=mountain_lower a inc dec pre suf b j hl hr hb hinc hdec hp hq (by omega) hd hup (by simpa only[hb] using hdown)
    change best≤c
    omega


theorem left_upper (a p:List Int) (M:Int) (hp:LeftProfilePrefix a p)
    (hb:∀i,0≤i ∧ i<Zlength a→Znth i a 0≤M) :
    ∀i,0≤i ∧ i<Zlength p→Znth i p 0≤M+i := by
  let q:=tabulate (Zlength p) (fun j=>M+j)
  have hq:Zlength q=Zlength p := tab_len _ _ (Zlength_nonneg p)
  have hd:∀i,0≤i ∧ i<Zlength q→Znth i a 0≤Znth i q 0 := by
    intro i hi;rw[tab_read _ _ i (by omega)]
    have hh:=hb i ⟨hi.1,lt_of_lt_of_le (by omega) hp.1.2⟩;omega
  have ho:∀i,0≤i ∧ i<Zlength q-1→Znth i q 0<Znth (i+1) q 0 := by
    intro i hi;rw[tab_read _ _ i (by omega),tab_read _ _ (i+1) (by omega)];omega
  intro i hi
  have hh:=hp.2.2.2 q hq hd ho i hi
  rw[tab_read _ _ i hi] at hh;exact hh

theorem right_upper (a p:List Int) (M:Int) (hp:RightProfileSuffix a p)
    (hb:∀i,0≤i ∧ i<Zlength a→Znth i a 0≤M) :
    ∀i,0≤i ∧ i<Zlength p→Znth i p 0≤M+Zlength p-1-i := by
  let q:=tabulate (Zlength p) (fun j=>M+Zlength p-1-j)
  have hq:Zlength q=Zlength p := tab_len _ _ (Zlength_nonneg p)
  have hd:∀i,0≤i ∧ i<Zlength q→Znth (Zlength a-Zlength q+i) a 0≤Znth i q 0 := by
    intro i hi;rw[tab_read _ _ i (by omega)]
    have hh:=hb (Zlength a-Zlength q+i) (by have hh:=hp.1.2;omega);omega
  have ho:∀i,0≤i ∧ i<Zlength q-1→Znth i q 0>Znth (i+1) q 0 := by
    intro i hi;rw[tab_read _ _ i (by omega),tab_read _ _ (i+1) (by omega)];omega
  intro i hi
  have hh:=hp.2.2.2 q hq hd ho i hi
  rw[tab_read _ _ i hi] at hh;exact hh

theorem prefix_initial (a inc:List Int) (hi:1≤Zlength inc) (hl:Zlength inc≤Zlength a) :
    PartialPrefixCosts a inc [Znth 0 inc 0-Znth 0 a 0] := by
  refine ⟨hi,hl,?_⟩
  intro j hj
  have hlen:Zlength ([Znth 0 inc 0-Znth 0 a 0]:List Int)=1 := rfl
  have he:j=0 := by omega
  subst j;rw[Znth0_cons,sum_range,SumLib.sum_Z_range_single]

theorem prefix_step (a inc pre:List Int) (i:Int) (hp:PartialPrefixCosts a inc pre)
    (hl:Zlength pre=i) (hi:1≤i ∧ i<Zlength inc) :
    PartialPrefixCosts a inc (pre++[Znth (i-1) pre 0+(Znth i inc 0-Znth i a 0)]) := by
  have hn:Zlength (pre++[Znth (i-1) pre 0+(Znth i inc 0-Znth i a 0)])=i+1 := by rw[LNDS.snoc_length,hl]
  refine ⟨by omega,hp.2.1,?_⟩
  intro j hj
  by_cases he:j=i
  · subst j;rw[←hl,LNDS.snoc_last,hl]
    have hh:=hp.2.2 (i-1) (by omega)
    unfold sum_range at hh ⊢
    rw[Int.sub_add_cancel] at hh
    rw[SumLib.sum_Z_range_extend_right 0 i _ (by omega),hh]
  · rw[LNDS.snoc_old pre _ j (by omega)]
    exact hp.2.2 j (by omega)

theorem prefix_full (a inc pre:List Int) (hp:PartialPrefixCosts a inc pre) (hl:Zlength pre=Zlength inc) :
    PrefixCosts a inc pre := ⟨hl,hp.2⟩

theorem suffix_initial (a dec:List Int) (hl:Zlength dec=Zlength a) (hn:1≤Zlength a) :
    PartialSuffixCosts a dec [Znth (Zlength a-1) dec 0-Znth (Zlength a-1) a 0] := by
  have hlen:Zlength ([Znth (Zlength a-1) dec 0-Znth (Zlength a-1) a 0]:List Int)=1 := rfl
  refine ⟨by omega,by omega,?_⟩
  intro j hj;have he:j=0 := by omega
  subst j
  rw[Znth0_cons,sum_range,hlen]
  change Znth (Zlength a-1) dec 0-Znth (Zlength a-1) a 0=SumLib.sum (fun k:Int=>0≤k ∧ k<0+1) (fun k=>Znth (Zlength dec-1+k) dec 0-Znth (Zlength a-1+k) a 0)
  rw[SumLib.sum_Z_range_single,hl]
  simp only[Int.add_zero]

theorem suffix_step (a dec suf:List Int) (i:Int) (hp:PartialSuffixCosts a dec suf)
    (hl:Zlength dec=Zlength a) (hs:Zlength suf=Zlength a-i-1)
    (hi:0≤i ∧ i<Zlength a-1) :
    PartialSuffixCosts a dec ((Znth 0 suf 0+(Znth i dec 0-Znth i a 0))::suf) := by
  let x:=Znth 0 suf 0+(Znth i dec 0-Znth i a 0)
  have hn:Zlength (x::suf)=Zlength suf+1 := Zlength_cons x suf
  refine ⟨by change Zlength (x::suf)≤Zlength dec;omega,hp.2.1,?_⟩
  intro j hj
  change 0≤j ∧ j<Zlength (x::suf) at hj
  change Znth j (x::suf) 0=sum_range j (Zlength (x::suf)-1)
    (fun k=>Znth (Zlength dec-Zlength (x::suf)+k) dec 0-Znth (Zlength a-Zlength (x::suf)+k) a 0)
  unfold sum_range
  rw[hn,Int.add_sub_cancel,hl]
  have he:Zlength a-(Zlength suf+1)=i := by omega
  rw[he]
  have shift:∀t,SumLib.sum (fun k:Int=>t+1≤k ∧ k<Zlength suf+1) (fun k=>Znth (i+k) dec 0-Znth (i+k) a 0)=
      SumLib.sum (fun k:Int=>t≤k ∧ k<Zlength suf) (fun k=>Znth (Zlength a-Zlength suf+k) dec 0-Znth (Zlength a-Zlength suf+k) a 0) := by
    intro t
    rw[SumLib.sum_Z_range_shift_1]
    apply SumLib.sum_Z_range_ext
    intro k hk
    rw[show i+(k+1)=Zlength a-Zlength suf+k by omega]
  by_cases hz:j=0
  · subst j
    rw[Znth0_cons,SumLib.sum_Z_range_cons 0 (Zlength suf+1) _ (by omega),shift 0]
    have hh:=hp.2.2 0 (by omega)
    unfold sum_range at hh
    rw[Int.sub_add_cancel,hl] at hh
    dsimp only[x]
    simp only[Int.add_zero]
    omega
  · rw[cons_old suf x j (by omega)]
    have hh:=hp.2.2 (j-1) (by omega)
    unfold sum_range at hh
    rw[Int.sub_add_cancel,hl] at hh
    have hshift:=shift (j-1)
    rw[Int.sub_add_cancel] at hshift
    rw[hshift];exact hh

theorem suffix_full (a dec suf:List Int) (hp:PartialSuffixCosts a dec suf) (hl:Zlength suf=Zlength dec) :
    SuffixCosts a dec suf := by
  refine ⟨hl,hp.2.1,?_⟩
  intro j hj
  have hh:=hp.2.2 j hj
  simpa only[hl,Int.sub_self,Int.zero_add] using hh

theorem prefix_bounds (a inc pre:List Int) (M:Int) (hp:PartialPrefixCosts a inc pre)
    (hdom:∀i,0≤i ∧ i<Zlength inc→0≤Znth i inc 0-Znth i a 0 ∧ Znth i inc 0-Znth i a 0≤M) :
    ∀j,0≤j ∧ j<Zlength pre→0≤Znth j pre 0 ∧ Znth j pre 0≤(j+1)*M := by
  intro j hj
  rw[hp.2.2 j hj,sum_range]
  have h:=SumLib.sum_Z_range_bounds 0 (j+1) (fun i=>Znth i inc 0-Znth i a 0) 0 M (by omega)
    (fun i hi=>hdom i ⟨hi.1,by have hh:=hp.1;omega⟩)
  simpa only[Int.sub_zero,Int.mul_zero] using h

theorem suffix_bounds (a dec suf:List Int) (M:Int) (hp:PartialSuffixCosts a dec suf)
    (hl:Zlength dec=Zlength a)
    (hdom:∀i,0≤i ∧ i<Zlength a→0≤Znth i dec 0-Znth i a 0 ∧ Znth i dec 0-Znth i a 0≤M) :
    ∀j,0≤j ∧ j<Zlength suf→0≤Znth j suf 0 ∧ Znth j suf 0≤(Zlength suf-j)*M := by
  intro j hj
  rw[hp.2.2 j hj,sum_range,Int.sub_add_cancel,hl]
  have h:=SumLib.sum_Z_range_bounds j (Zlength suf)
    (fun i=>Znth (Zlength a-Zlength suf+i) dec 0-Znth (Zlength a-Zlength suf+i) a 0) 0 M (by omega)
    (fun i hi=>hdom (Zlength a-Zlength suf+i) (by have hh:=hp.1;omega))
  simpa only[Int.mul_zero] using h


theorem peak_nonneg (a inc dec pre suf:List Int) (peak:Int)
    (hl:Zlength inc=Zlength a) (hr:Zlength dec=Zlength a)
    (hinc:LeftProfilePrefix a inc) (hdec:RightProfileSuffix a dec)
    (hp:PrefixCosts a inc pre) (hq:SuffixCosts a dec suf) (hk:0≤peak ∧ peak<Zlength a) :
    0≤PeakCostValue a inc dec pre suf peak := by
  obtain ⟨b,hb,hd,hm,hcost⟩:=peak_attainable a inc dec pre suf peak hl hr hinc hdec hp hq hk
  rw[hcost,fold_difference a b hb]
  exact SumLib.sum_nonneg _ _ (fun j hj=>by have hh:=hd j hj;omega)

theorem peak_upper (a inc dec pre suf:List Int) (peak M:Int)
    (hinc:Znth peak a 0≤Znth peak inc 0) (hdec:Znth peak a 0≤Znth peak dec 0)
    (hp:Znth peak pre 0≤M) (hq:Znth peak suf 0≤M) :
    PeakCostValue a inc dec pre suf peak≤2*M := by
  unfold PeakCostValue
  omega

theorem best_take (a inc dec pre suf:List Int) (i best:Int)
    (hb:BestPeakPrefix a inc dec pre suf i best) (hi:0≤i ∧ i<Zlength a)
    (hn:∀k,0≤k ∧ k<i→0≤PeakCostValue a inc dec pre suf k)
    (hc:best<0 ∨ PeakCostValue a inc dec pre suf i≤best) :
    BestPeakPrefix a inc dec pre suf (i+1) (PeakCostValue a inc dec pre suf i) := by
  apply Or.inr
  refine ⟨by omega,by omega,i,hi.1,by omega,rfl,?_⟩
  intro j hj
  by_cases he:j=i
  · rw[he]
  rcases hb with ⟨hz,hbest⟩|⟨hi0,hi1,k,hk0,hk,heq,hmin⟩
  · omega
  have hh:=hmin j (by omega)
  have hkn:=hn k ⟨hk0,hk⟩
  rcases hc with hc|hc <;> omega

theorem best_keep (a inc dec pre suf:List Int) (i best:Int)
    (hb:BestPeakPrefix a inc dec pre suf i best) (hi:0≤i ∧ i<Zlength a)
    (hn:0≤best) (hc:best≤PeakCostValue a inc dec pre suf i) :
    BestPeakPrefix a inc dec pre suf (i+1) best := by
  rcases hb with ⟨hz,he⟩|⟨hi0,hi1,k,hk0,hk,he,hmin⟩
  · omega
  refine Or.inr ⟨by omega,by omega,k,hk0,by omega,he,?_⟩
  intro j hj
  by_cases hjk:j=i
  · rw[hjk];exact hc
  · exact hmin j (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P050_847H_load_testing_lib
