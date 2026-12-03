import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import SumLib.ZRange
import Mathlib.Data.List.Perm.Basic
set_option maxHeartbeats 1000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib
open AUXLib

def CaveOrderWorks (caves:List (List Int)) (power:Int):Prop:=
  ∃order:List Int,order.Perm (SumLib.Zrange 1 (Zlength caves+1)) ∧
    ∀ci j,0≤ci ∧ ci<Zlength caves →
      0≤j ∧ j<Zlength (Znth (Znth ci order 1-1) caves []) →
      power+((SumLib.Zrange 0 ci).map (fun q=>Zlength (Znth (Znth q order 1-1) caves []))).sum+j>
        Znth j (Znth (Znth ci order 1-1) caves []) 0
def Pre (_:List (List Int)):Prop:=True
def Spec (caves:List (List Int)) (out:Int):Prop:=
  CaveOrderWorks caves out ∧ ∀p,CaveOrderWorks caves p → out≤p
def CaveSummaryBridge (caves:List (List Int)) (req gain:List Int):Prop:=
  Zlength req=Zlength caves ∧ Zlength gain=Zlength caves ∧
  ∀i,0≤i ∧ i<Zlength caves →
    Znth i gain 0=Zlength (Znth i caves []) ∧
    (∀j,0≤j ∧ j<Zlength (Znth i caves []) → Znth j (Znth i caves []) 0+1-j≤Znth i req 0) ∧
    ∃j,0≤j ∧ j<Zlength (Znth i caves []) ∧ Znth i req 0=Znth j (Znth i caves []) 0+1-j
def ParallelPermutation (r g r' g':List Int):Prop:=(r.zip g).Perm (r'.zip g')
def HeapParentsFrom (r:List Int) (lo hi:Int):Prop:=
  ∀c,1≤c ∧ c≤hi → lo≤(c-1)/2 → Znth c r 0≤Znth ((c-1)/2) r 0
def HeapOrderedExceptAtFrom (r:List Int) (lo hi bad:Int):Prop:=
  ∀c,1≤c ∧ c≤hi → lo≤(c-1)/2 → (c-1)/2≠bad → Znth c r 0≤Znth ((c-1)/2) r 0
def SelectedLargerChild (r:List Int) (root hi child:Int):Prop:=
  (child=2*root+1 ∨ child=2*root+2) ∧ child≤hi ∧
  (2*root+1≤hi → Znth (2*root+1) r 0≤Znth child r 0) ∧
  (2*root+2≤hi → Znth (2*root+2) r 0≤Znth child r 0)
def HeapSortState (r0 g0 r g:List Int) (hi:Int):Prop:=
  Zlength r=Zlength r0 ∧ Zlength g=Zlength g0 ∧ ParallelPermutation r0 g0 r g ∧
  HeapParentsFrom r 0 hi ∧ ListLib.increasing (sublist (hi+1) (Zlength r) r) ∧
  ∀p q,0≤p ∧ p≤hi → hi<q ∧ q<Zlength r → Znth p r 0≤Znth q r 0
def GreedyNeed (r g:List Int) (done need:Int):Prop:=
  0≤need ∧ (∀k,0≤k ∧ k<done → Znth k r 0-ListLib.sum (sublist 0 k g)≤need) ∧
  (need=0 ∨ ∃k,0≤k ∧ k<done ∧ need=Znth k r 0-ListLib.sum (sublist 0 k g))
def SortedCaveSummaries (caves:List (List Int)) (r0 g0 r g:List Int):Prop:=
  CaveSummaryBridge caves r0 g0 ∧ ParallelPermutation r0 g0 r g ∧ ListLib.increasing r
def CaveInputBounds (caves:List (List Int)):Prop:=
  (1≤Zlength caves ∧ Zlength caves≤100000) ∧
  (∀i,0≤i ∧ i<Zlength caves → 0<Zlength (Znth i caves []) ∧ Zlength (Znth i caves [])≤100000) ∧
  Zlength caves.flatten≤100000 ∧
  ∀k,0≤k ∧ k<Zlength caves.flatten → 1≤Znth k caves.flatten 0 ∧ Znth k caves.flatten 0≤1000000000
def CaveSummaryBounds (r g:List Int):Prop:=
  Zlength r=Zlength g ∧ (0≤ListLib.sum g ∧ ListLib.sum g≤100000) ∧
  ∀i,0≤i ∧ i<Zlength r → (1≤Znth i r 0 ∧ Znth i r 0≤1000000001) ∧
    (1≤Znth i g 0 ∧ Znth i g 0≤100000)

theorem greedy_init (r g:List Int):GreedyNeed r g 0 0:=by
  exact ⟨le_refl _,by intro k hk;omega,Or.inl rfl⟩
theorem greedy_raise (r g:List Int) (i need gained:Int) (hi:0≤i)
    (hg:gained=ListLib.sum (sublist 0 i g)) (hn:GreedyNeed r g i need)
    (hr:need<Znth i r 0-gained):GreedyNeed r g (i+1) (Znth i r 0-gained):=by
  refine ⟨by have:=hn.1;omega,?_,Or.inr ⟨i,hi,by omega,by rw[hg]⟩⟩
  intro k hk
  by_cases he:k=i
  · subst k;rw[hg]
  · have:=hn.2.1 k (by omega);omega
theorem greedy_keep (r g:List Int) (i need gained:Int)
    (hg:gained=ListLib.sum (sublist 0 i g)) (hn:GreedyNeed r g i need)
    (hr:Znth i r 0-gained≤need):GreedyNeed r g (i+1) need:=by
  refine ⟨hn.1,?_,?_⟩
  · intro k hk
    by_cases he:k=i
    · subst k;simpa only[hg] using hr
    · exact hn.2.1 k (by omega)
  · rcases hn.2.2 with h|⟨k,hk,hki,he⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,by omega,he⟩
theorem parent_bounds (c:Int) (hc:1≤c):0≤(c-1)/2 ∧ (c-1)/2<c:=by omega
theorem children_iff (c p:Int) (hc:1≤c): (c-1)/2=p ↔ c=2*p+1 ∨ c=2*p+2:=by omega
theorem selected_parent (r:List Int) (root hi child:Int) (hr:0≤root)
    (hs:SelectedLargerChild r root hi child):(child-1)/2=root ∧ root<child:=by
  rcases hs.1 with h|h <;> omega
theorem heap_stop (r:List Int) (lo hi root child:Int)
    (he:HeapOrderedExceptAtFrom r lo hi root) (hs:SelectedLargerChild r root hi child)
    (hstop:Znth child r 0≤Znth root r 0):HeapParentsFrom r lo hi:=by
  intro c hc hlo
  by_cases hp:(c-1)/2=root
  · rw[hp]
    rcases (children_iff c root hc.1).mp hp with h|h
    · subst c;exact le_trans (hs.2.2.1 hc.2) hstop
    · subst c;exact le_trans (hs.2.2.2 hc.2) hstop
  · exact he c hc hlo hp
theorem heap_leaf (r:List Int) (lo hi root:Int)
    (he:HeapOrderedExceptAtFrom r lo hi root) (hl:hi<2*root+1):HeapParentsFrom r lo hi:=by
  intro c hc hlo
  apply he c hc hlo
  intro hp
  rcases (children_iff c root hc.1).mp hp with h|h <;> omega
theorem heap_vacuous (r:List Int) (n:Int):HeapParentsFrom r (n/2) (n-1):=by
  intro c hc hlo;omega
theorem heap_except_previous (r:List Int) (lo hi:Int) (h:HeapParentsFrom r (lo+1) hi):
    HeapOrderedExceptAtFrom r lo hi lo:=by
  intro c hc hlo hne
  exact h c hc (by omega)
theorem heap_root_max (r:List Int) (hi:Int) (h:HeapParentsFrom r 0 hi)
    (i:Int) (hi':0≤i ∧ i≤hi):Znth i r 0≤Znth 0 r 0:=by
  have aux:∀n:Nat,(n:Int)≤hi → Znth n r 0≤Znth 0 r 0:=by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz:n=0
      · subst n;exact le_refl _
      · have hb:=parent_bounds n (by omega)
        have hp:=h n ⟨by omega,hn⟩ hb.1
        have hh:=ih (((n:Int)-1)/2).toNat (by omega) (by omega)
        rw[Int.toNat_of_nonneg hb.1] at hh
        exact le_trans hp hh
  have hh:=aux i.toNat (by omega)
  simpa only[Int.toNat_of_nonneg hi'.1] using hh

def PairWorks:List (Int×Int)→Int→Prop
  | [],_=>True
  | x::xs,p=>x.1≤p ∧ PairWorks xs (p+x.2)
theorem pair_move_front (pre:List (Int×Int)) (x:Int×Int) (suf:List (Int×Int)) (p:Int)
    (hw:PairWorks (pre++x::suf) p) (hmin:∀y∈pre,x.1≤y.1) (hg:0≤x.2):
    PairWorks (x::pre++suf) p:=by
  induction pre generalizing p with
  | nil => exact hw
  | cons y ys ih =>
    have hm:=hmin y (List.mem_cons_self ..)
    have ht:=ih (p+y.2) hw.2 (fun z hz=>hmin z (List.mem_cons_of_mem y hz))
    refine ⟨le_trans hm hw.1,?_,?_⟩
    · have:=hw.1;omega
    · have he:p+x.2+y.2=p+y.2+x.2:=by omega
      rw[he];exact ht.2

theorem pair_sorted_permutation (target source:List (Int×Int)) (p:Int)
    (hs:target.Pairwise (fun x y=>x.1≤y.1)) (hg:∀x∈target,0≤x.2)
    (hp:source.Perm target) (hw:PairWorks source p):PairWorks target p:=by
  induction target generalizing source p with
  | nil => trivial
  | cons x xs ih =>
    have hx:x∈source:=hp.mem_iff.mpr (List.mem_cons_self ..)
    obtain ⟨a,b,he,_⟩:=List.eq_append_cons_of_mem hx
    subst source
    have hr:(a++b).Perm xs:=(List.perm_middle.symm.trans hp).cons_inv
    have hsort:=List.pairwise_cons.mp hs
    have hm:=pair_move_front a x b p hw
      (fun y hy=>hsort.1 y (hr.mem_iff.mp (List.mem_append_left b hy)))
      (hg x (List.mem_cons_self ..))
    exact ⟨hm.1,ih (a++b) (p+x.2) hsort.2
      (fun y hy=>hg y (List.mem_cons_of_mem x hy)) hr hm.2⟩

def swapAt {A:Type} (l:List A) (i j:Int) (d:A):List A:=
  replace_Znth j (Znth i l d) (replace_Znth i (Znth j l d) l)
theorem swap_length {A:Type} (l:List A) (i j:Int) (d:A):Zlength (swapAt l i j d)=Zlength l:=by
  simp only[swapAt,Zlength_replace_Znth]
theorem swap_get_left {A:Type} (l:List A) (i j:Int) (d:A)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) (hne:i≠j):
    Znth i (swapAt l i j d) d=Znth j l d:=by
  unfold swapAt
  rw[Znth_replace_Znth_Diff d _ j i _ (by simpa only[Zlength_replace_Znth] using hj)
    (by simpa only[Zlength_replace_Znth] using hi) (Ne.symm hne),Znth_replace_Znth_Same d l i _ hi]
theorem swap_get_right {A:Type} (l:List A) (i j:Int) (d:A)
    (hj:0≤j ∧ j<Zlength l):Znth j (swapAt l i j d) d=Znth i l d:=by
  unfold swapAt
  exact Znth_replace_Znth_Same d _ j _ (by simpa only[Zlength_replace_Znth] using hj)
theorem swap_get_other {A:Type} (l:List A) (i j k:Int) (d:A)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l) (hk:0≤k ∧ k<Zlength l)
    (hki:k≠i) (hkj:k≠j):Znth k (swapAt l i j d) d=Znth k l d:=by
  unfold swapAt
  rw[Znth_replace_Znth_Diff d _ j k _ (by simpa only[Zlength_replace_Znth] using hj)
    (by simpa only[Zlength_replace_Znth] using hk) (Ne.symm hkj),
    Znth_replace_Znth_Diff d l i k _ hi hk (Ne.symm hki)]
theorem heap_swap (r:List Int) (lo root hi child:Int)
    (hl:0≤lo ∧ lo≤root) (hr:root≤hi) (hh:hi<Zlength r)
    (hs:SelectedLargerChild r root hi child) (hup:Znth root r 0<Znth child r 0)
    (he:HeapOrderedExceptAtFrom r lo hi root)
    (hin:1≤root → lo≤(root-1)/2 → Znth child r 0≤Znth ((root-1)/2) r 0):
    HeapOrderedExceptAtFrom (swapAt r root child 0) lo hi child:=by
  have hc:=selected_parent r root hi child (by omega) hs
  have hri:0≤root ∧ root<Zlength r:=by omega
  have hci:0≤child ∧ child<Zlength r:=by have:=hs.2.1;omega
  have hleft:=swap_get_left r root child 0 hri hci (by omega)
  have hright:=swap_get_right r root child 0 hci
  intro k hk hlo hne
  have hpb:=parent_bounds k hk.1
  have hki:0≤k ∧ k<Zlength r:=by omega
  have hpi:0≤(k-1)/2 ∧ (k-1)/2<Zlength r:=by omega
  by_cases hp:(k-1)/2=root
  · rw[hp,hleft]
    by_cases hkc:k=child
    · subst k;rw[hright];omega
    · rw[swap_get_other r root child k 0 hri hci hki (by omega) hkc]
      rcases (children_iff k root hk.1).mp hp with h|h
      · subst k;exact hs.2.2.1 hk.2
      · subst k;exact hs.2.2.2 hk.2
  · rw[swap_get_other r root child ((k-1)/2) 0 hri hci hpi hp hne]
    by_cases hkr:k=root
    · subst k;rw[hleft];exact hin hk.1 hlo
    · have hkc:k≠child:=by intro h;subst k;exact hp hc.1
      rw[swap_get_other r root child k 0 hri hci hki hkr hkc]
      exact he k hk hlo hp
theorem heap_swap_descendant (r:List Int) (lo root hi child d:Int)
    (hl:0≤lo ∧ lo≤root) (hr:root≤hi) (hh:hi<Zlength r)
    (hs:SelectedLargerChild r root hi child) (he:HeapOrderedExceptAtFrom r lo hi root)
    (hd:d=2*child+1 ∨ d=2*child+2) (hdh:d≤hi):
    Znth d (swapAt r root child 0) 0≤Znth ((child-1)/2) (swapAt r root child 0) 0:=by
  have hc:=selected_parent r root hi child (by omega) hs
  have hdp:(d-1)/2=child:=by rcases hd with h|h <;> omega
  have hdc:child<d:=by rcases hd with h|h <;> omega
  have hri:0≤root ∧ root<Zlength r:=by omega
  have hci:0≤child ∧ child<Zlength r:=by omega
  have hdi:0≤d ∧ d<Zlength r:=by omega
  have hedge:=he d ⟨by omega,hdh⟩ (by omega) (by omega)
  rw[hdp] at hedge
  rw[hc.1,swap_get_left r root child 0 hri hci (by omega),
    swap_get_other r root child d 0 hri hci hdi (by omega) (by omega)]
  exact hedge

theorem perm_exchange_head {A:Type} (l:List A) (x d:A) (j:Nat) (hj:j<l.length):
    (x::l).Perm (l.getD j d::replace_nth j l x):=by
  induction l generalizing j with
  | nil => simp only[List.length_nil] at hj;omega
  | cons y ys ih =>
    cases j with
    | zero => exact List.Perm.swap y x ys
    | succ j =>
      have ht:=ih j (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hj)
      change (x::y::ys).Perm (ys.getD j d::y::replace_nth j ys x)
      exact (List.Perm.swap y x ys).trans ((ht.cons y).trans (List.Perm.swap _ _ _))
theorem perm_swap_nat {A:Type} (l:List A) (d:A) (i j:Nat) (hi:i<l.length) (hj:j<l.length):
    l.Perm (replace_nth j (replace_nth i l (l.getD j d)) (l.getD i d)):=by
  induction l generalizing i j with
  | nil => simp only[List.length_nil] at hi;omega
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact List.Perm.refl _
      | succ j => exact perm_exchange_head xs x d j (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hj)
    | succ i =>
      cases j with
      | zero => exact perm_exchange_head xs x d i (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hi)
      | succ j =>
        exact (ih i j (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hi)
          (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hj)).cons x
theorem swap_perm {A:Type} (l:List A) (i j:Int) (d:A)
    (hi:0≤i ∧ i<Zlength l) (hj:0≤j ∧ j<Zlength l):l.Perm (swapAt l i j d):=by
  simp only[Zlength,Int.ofNat_eq_coe] at hi hj
  exact perm_swap_nat l d i.toNat j.toNat (by omega) (by omega)
theorem zip_replace_nat {A B:Type} (r:List A) (g:List B) (i:Nat) (a:A) (b:B):
    (replace_nth i r a).zip (replace_nth i g b)=replace_nth i (r.zip g) (a,b):=by
  induction r generalizing g i with
  | nil => simp only[replace_nth,List.zip_nil_left]
  | cons x xs ih =>
    cases g with
    | nil => simp only[replace_nth,List.zip_nil_right]
    | cons y ys =>
      cases i with
      | zero => rfl
      | succ i => exact congrArg (List.cons (x,y)) (ih ys i)
theorem zip_get {A B:Type} (r:List A) (g:List B) (i:Int) (a:A) (b:B)
    (hl:Zlength r=Zlength g) (hi:0≤i ∧ i<Zlength r):
    Znth i (r.zip g) (a,b)=(Znth i r a,Znth i g b):=by
  have hn:∀n:Nat,n<r.length → r.length=g.length →
      (r.zip g).getD n (a,b)=(r.getD n a,g.getD n b):=by
    clear hl hi
    intro n
    induction r generalizing g n with
    | nil => intro h; simp only[List.length_nil] at h;omega
    | cons x xs ih =>
      cases g with
      | nil => intro _ h;simp only[List.length_cons,List.length_nil] at h;omega
      | cons y ys =>
        intro h hh
        cases n with
        | zero => rfl
        | succ n => exact ih ys n (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using h) (by simpa only[List.length_cons,Nat.succ.injEq] using hh)
  simp only[Zlength,Int.ofNat_eq_coe] at hi hl
  exact hn i.toNat (by omega) (by omega)
theorem parallel_swap (r g:List Int) (i j:Int)
    (hl:Zlength r=Zlength g) (hi:0≤i ∧ i<Zlength r) (hj:0≤j ∧ j<Zlength r):
    ParallelPermutation r g (swapAt r i j 0) (swapAt g i j 0):=by
  unfold ParallelPermutation swapAt
  change (r.zip g).Perm ((replace_nth j.toNat (replace_nth i.toNat r (Znth j r 0)) (Znth i r 0)).zip
    (replace_nth j.toNat (replace_nth i.toNat g (Znth j g 0)) (Znth i g 0)))
  rw[zip_replace_nat,zip_replace_nat,←zip_get r g i 0 0 hl hi,←zip_get r g j 0 0 hl hj]
  simp only[Zlength,Int.ofNat_eq_coe] at hi hj hl
  apply perm_swap_nat
  · simp only[List.length_zip];omega
  · simp only[List.length_zip];omega

theorem sum_eq (l:List Int):ListLib.sum l=l.sum:=by
  induction l with
  | nil => rfl
  | cons x xs ih => change x+ListLib.sum xs=x+xs.sum;rw[ih]
theorem pair_thresholds_nat (ps:List (Int×Int)) (p:Int):PairWorks ps p ↔
    ∀k:Nat,k<ps.length → (ps.getD k (0,0)).1≤p+((ps.take k).map Prod.snd).sum:=by
  induction ps generalizing p with
  | nil => simp only[PairWorks,List.length_nil,Nat.not_lt_zero,false_implies,forall_const]
  | cons x xs ih =>
    constructor
    · intro h k hk
      cases k with
      | zero => simpa only[List.getD_cons_zero,List.take_zero,List.map_nil,List.sum_nil,add_zero] using h.1
      | succ k =>
        have ht:=(ih (p+x.2)).mp h.2 k (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hk)
        change (xs.getD k (0,0)).1≤p+(x.2+((xs.take k).map Prod.snd).sum)
        omega
    · intro h
      refine ⟨?_,(ih (p+x.2)).mpr ?_⟩
      · have hh:=h 0 (by simp only[List.length_cons];omega)
        simpa only[List.getD_cons_zero,List.take_zero,List.map_nil,List.sum_nil,add_zero] using hh
      · intro k hk
        have hh:=h (k+1) (by simpa only[List.length_cons,Nat.succ_lt_succ_iff] using hk)
        change (xs.getD k (0,0)).1≤p+(x.2+((xs.take k).map Prod.snd).sum) at hh
        omega
theorem pair_thresholds (ps:List (Int×Int)) (p:Int):PairWorks ps p ↔
    ∀k:Int,0≤k ∧ k<Zlength ps → (Znth k ps (0,0)).1≤p+ListLib.sum ((sublist 0 k ps).map Prod.snd):=by
  rw[pair_thresholds_nat]
  constructor
  · intro h k hk
    simpa only[Znth,sublist,Int.toNat_zero,List.drop_zero,sum_eq] using h k.toNat (by simp only[Zlength,Int.ofNat_eq_coe] at hk;omega)
  · intro h k hk
    have hh:=h k ⟨by omega,by simp only[Zlength,Int.ofNat_eq_coe];omega⟩
    simpa only[Znth,sublist,Int.toNat_natCast,Int.toNat_zero,List.drop_zero,sum_eq] using hh
theorem getD_in {A:Type} (l:List A) (d:A) {i:Nat} (hi:i<l.length):l.getD i d=l[i]:=by
  simp only[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
theorem map_getD {A B:Type} (f:A→B) (l:List A) (n:Nat) (a:A) (b:B) (hn:n<l.length):
    (l.map f).getD n b=f (l.getD n a):=by
  rw[getD_in _ _ (by simpa only[List.length_map] using hn),getD_in _ _ hn,List.getElem_map]
theorem map_Znth {A B:Type} (f:A→B) (l:List A) (i:Int) (a:A) (b:B) (hi:0≤i ∧ i<Zlength l):
    Znth i (l.map f) b=f (Znth i l a):=by
  apply map_getD
  simp only[Zlength,Int.ofNat_eq_coe] at hi;omega
theorem map_sublist {A B:Type} (f:A→B) (l:List A) (i:Int):
    (sublist 0 i l).map f=sublist 0 i (l.map f):=by
  simp only[sublist,Int.toNat_zero,List.drop_zero,List.map_take]
theorem range_aux_nat (n:Nat) (low:Int):
    SumLib.Zrange_aux low n=(List.range n).map (fun (k:Nat)=>low+(k:Int)):=by
  induction n generalizing low with
  | zero => rfl
  | succ n ih =>
    rw[SumLib.Zrange_aux,ih,List.range_succ_eq_map,List.map_cons,List.map_map]
    congr 1
    · omega
    · apply List.map_congr_left;intro k _;simp only[Function.comp_apply,Nat.cast_add,Nat.cast_one];omega
theorem range_nat (low high:Int) (h:low≤high):
    SumLib.Zrange low high=(List.range (high-low).toNat).map (fun (k:Nat)=>low+(k:Int)):=by
  exact range_aux_nat _ _
theorem range_length (low high:Int) (h:low≤high):Zlength (SumLib.Zrange low high)=high-low:=by
  rw[range_nat low high h]
  simp only[Zlength,Int.ofNat_eq_coe,List.length_map,List.length_range,Int.toNat_of_nonneg (by omega:0≤high-low)]
theorem range_get (low high i:Int) (hl:low≤high) (hi:0≤i ∧ i<high-low):
    Znth i (SumLib.Zrange low high) 0=low+i:=by
  rw[range_nat low high hl,map_Znth _ _ i 0 0 (by simp only[Zlength,Int.ofNat_eq_coe,List.length_range];omega)]
  have hn:i.toNat<(List.range (high-low).toNat).length:=by rw[List.length_range];omega
  simp only[Znth,getD_in _ _ hn,List.getElem_range,Int.toNat_of_nonneg hi.1]
theorem range_shift (n:Int) (hn:0≤n):
    (SumLib.Zrange 0 n).map (fun i=>i+1)=SumLib.Zrange 1 (n+1):=by
  rw[range_nat 0 n hn,range_nat 1 (n+1) (by omega),List.map_map]
  simp only[Int.sub_zero,Int.add_sub_cancel,zero_add,Function.comp_apply]
  apply List.map_congr_left;intro k _;change (k:Int)+1=1+(k:Int);omega
theorem range_unshift (n:Int) (hn:0≤n):
    (SumLib.Zrange 1 (n+1)).map (fun i=>i-1)=SumLib.Zrange 0 n:=by
  rw[←range_shift n hn,List.map_map]
  change (SumLib.Zrange 0 n).map (fun i=>(i+1)-1)=_
  simp only[Int.add_sub_cancel,List.map_id']
theorem range_map_prefix {A:Type} (l:List A) (d:A) (k:Int) (hk:0≤k ∧ k≤Zlength l):
    (SumLib.Zrange 0 k).map (fun (j:Int)=>Znth j l d)=sublist 0 k l:=by
  rw[range_nat 0 k hk.1,List.map_map]
  simp only[Int.sub_zero,zero_add,Function.comp_apply,sublist,Int.toNat_zero,List.drop_zero]
  apply List.ext_getElem
  · simp only[List.length_map,List.length_range,List.length_take];simp only[Zlength,Int.ofNat_eq_coe] at hk;omega
  · intro i hi hj
    simp only[List.getElem_map,List.getElem_range,List.getElem_take,Znth,Int.toNat_natCast]
    apply getD_in
theorem zip_indexed (r g:List Int) (hl:Zlength r=Zlength g):
    r.zip g=(SumLib.Zrange 0 (Zlength r)).map (fun i=>(Znth i r 0,Znth i g 0)):=by
  have he:=range_map_prefix (r.zip g) (0,0) (Zlength r) ⟨Zlength_nonneg r,by simp only[Zlength,Int.ofNat_eq_coe,List.length_zip] at *;omega⟩
  have hz:Zlength (r.zip g)=Zlength r:=by simp only[Zlength,Int.ofNat_eq_coe,List.length_zip] at *;omega
  rw[sublist_self _ _ hz.symm] at he
  rw[←he]
  apply List.map_congr_left
  intro i hi
  exact zip_get r g i 0 0 hl ((SumLib.In_Zrange 0 (Zlength r) i).mpr hi)

def SummaryAt (r g:List Int) (i:Int):Int×Int:=(Znth (i-1) r 0,Znth (i-1) g 0)
theorem zip_one_indexed (r g:List Int) (hl:Zlength r=Zlength g):
    r.zip g=(SumLib.Zrange 1 (Zlength r+1)).map (SummaryAt r g):=by
  rw[←range_shift _ (Zlength_nonneg r),List.map_map,zip_indexed r g hl]
  apply List.map_congr_left
  intro i _
  change (Znth i r 0,Znth i g 0)=(Znth (i+1-1) r 0,Znth (i+1-1) g 0)
  rw[Int.add_sub_cancel]
theorem order_length (caves:List (List Int)) (order:List Int)
    (hp:order.Perm (SumLib.Zrange 1 (Zlength caves+1))):Zlength order=Zlength caves:=by
  have h:Zlength order=Zlength (SumLib.Zrange 1 (Zlength caves+1)):=congrArg Int.ofNat hp.length_eq
  rw[range_length 1 _ (by have:=Zlength_nonneg caves;omega)] at h;omega
theorem order_index (caves:List (List Int)) (order:List Int)
    (hp:order.Perm (SumLib.Zrange 1 (Zlength caves+1))) (i:Int) (hi:0≤i ∧ i<Zlength caves):
    0≤Znth i order 1-1 ∧ Znth i order 1-1<Zlength caves:=by
  have hl:=order_length caves order hp
  have hm:Znth i order 1∈order:=by
    unfold Znth
    have hn:i.toNat<order.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hl hi;omega
    rw[getD_in order 1 hn]
    exact List.getElem_mem hn
  have hb:=(SumLib.In_Zrange 1 (Zlength caves+1) (Znth i order 1)).mpr (hp.mem_iff.mp hm)
  omega
theorem prefix_gain (caves:List (List Int)) (r g order:List Int) (k:Int)
    (hb:CaveSummaryBridge caves r g) (hp:order.Perm (SumLib.Zrange 1 (Zlength caves+1)))
    (hk:0≤k ∧ k≤Zlength caves):
    ListLib.sum ((sublist 0 k (order.map (SummaryAt r g))).map Prod.snd)=
      ((SumLib.Zrange 0 k).map (fun q=>Zlength (Znth (Znth q order 1-1) caves []))).sum:=by
  have hl:=order_length caves order hp
  rw[←map_sublist,←range_map_prefix order 1 k (by omega),List.map_map,List.map_map,sum_eq]
  congr 1
  apply List.map_congr_left
  intro q hq
  have hqr:=(SumLib.In_Zrange 0 k q).mpr hq
  exact (hb.2.2 (Znth q order 1-1) (order_index caves order hp q (by omega))).1
theorem indexed_works_iff (caves:List (List Int)) (r g order:List Int) (p:Int)
    (hb:CaveSummaryBridge caves r g) (hp:order.Perm (SumLib.Zrange 1 (Zlength caves+1))):
    PairWorks (order.map (SummaryAt r g)) p ↔
      ∀ci j,0≤ci ∧ ci<Zlength caves →
        0≤j ∧ j<Zlength (Znth (Znth ci order 1-1) caves []) →
        p+((SumLib.Zrange 0 ci).map (fun q=>Zlength (Znth (Znth q order 1-1) caves []))).sum+j>
          Znth j (Znth (Znth ci order 1-1) caves []) 0:=by
  rw[pair_thresholds]
  have hl:=order_length caves order hp
  have hm:Zlength (order.map (SummaryAt r g))=Zlength caves:=by simpa only[Zlength,List.length_map] using hl
  constructor
  · intro h ci j hci hj
    have ht:=h ci (by omega)
    rw[map_Znth _ order ci 1 (0,0) (by omega),prefix_gain caves r g order ci hb hp (by omega)] at ht
    have hu:=(hb.2.2 _ (order_index caves order hp ci hci)).2.1 j hj
    change Znth (Znth ci order 1-1) r 0≤_ at ht
    omega
  · intro h ci hci
    rw[hm] at hci
    rw[map_Znth _ order ci 1 (0,0) (by omega),prefix_gain caves r g order ci hb hp (by omega)]
    obtain ⟨j,hj,hjl,he⟩:=(hb.2.2 _ (order_index caves order hp ci hci)).2.2
    have ht:=h ci j hci ⟨hj,hjl⟩
    change Znth (Znth ci order 1-1) r 0≤_
    omega
theorem indexed_pairs_exist (caves:List (List Int)) (r g:List Int) (target:List (Int×Int))
    (hb:CaveSummaryBridge caves r g) (hp:(r.zip g).Perm target):
    ∃order:List Int,order.Perm (SumLib.Zrange 1 (Zlength caves+1)) ∧ target=order.map (SummaryAt r g):=by
  have he:r.zip g=(SumLib.Zrange 1 (Zlength caves+1)).map (SummaryAt r g):=by
    rw[zip_one_indexed r g (by have:=hb.1;have:=hb.2.1;omega),hb.1]
  have hh:target.Perm ((SumLib.Zrange 1 (Zlength caves+1)).map (SummaryAt r g)):=by rw[←he];exact hp.symm
  have hx:Relation.Comp (fun t o=>t=o.map (SummaryAt r g)) List.Perm target (SumLib.Zrange 1 (Zlength caves+1)):=by
    rw[List.eq_map_comp_perm];exact hh
  obtain ⟨order,heq,hperm⟩:=hx
  exact ⟨order,hperm,heq⟩

theorem sorted_pairs (ps:List (Int×Int)) (hs:mono_nondec (ps.map Prod.fst)):
    ps.Pairwise (fun x y=>x.1≤y.1):=by
  induction ps with
  | nil => exact .nil
  | cons x xs ih =>
    have hh:=(mono_nondec_cons x.1 (xs.map Prod.fst)).mp hs
    apply List.pairwise_cons.mpr
    exact ⟨fun y hy=>hh.1.mem (List.mem_map_of_mem hy),ih hh.2⟩
theorem zip_thresholds (r g:List Int) (p:Int) (hl:Zlength r=Zlength g):PairWorks (r.zip g) p ↔
    ∀k,0≤k ∧ k<Zlength r → Znth k r 0≤p+ListLib.sum (sublist 0 k g):=by
  have hlNat:r.length=g.length:=by simpa only[Zlength,Int.ofNat_eq_coe,Int.natCast_inj] using hl
  have hz:Zlength (r.zip g)=Zlength r:=by simp only[Zlength,List.length_zip,hlNat,Nat.min_self]
  have hs:(r.zip g).map Prod.snd=g:=List.map_snd_zip (by omega)
  rw[pair_thresholds]
  constructor
  · intro h k hk
    have hh:=h k (by omega)
    rw[zip_get r g k 0 0 hl hk,map_sublist,hs] at hh
    exact hh
  · intro h k hk
    rw[hz] at hk
    rw[zip_get r g k 0 0 hl hk,map_sublist,hs]
    exact h k hk
theorem greedy_spec (caves:List (List Int)) (r0 g0 r g:List Int) (need:Int)
    (hin:CaveInputBounds caves) (hs:SortedCaveSummaries caves r0 g0 r g)
    (hb:CaveSummaryBounds r g) (hn:GreedyNeed r g (Zlength caves) need):Spec caves need:=by
  have hlen:r.length=g.length:=by simpa only[Zlength,Int.ofNat_eq_coe,Int.natCast_inj] using hb.1
  have h0:r0.length=g0.length:=by
    have hr:=hs.1.1;have hg:=hs.1.2.1
    simp only[Zlength,Int.ofNat_eq_coe] at hr hg;omega
  have hp:(r0.zip g0).Perm (r.zip g):=hs.2.1
  have hl:Zlength r=Zlength caves:=by
    have he:=hp.length_eq
    simp only[List.length_zip,hlen,h0,Nat.min_self] at he
    have hr:=hs.1.1
    simp only[Zlength,Int.ofNat_eq_coe] at hr ⊢;omega
  have hneed:PairWorks (r.zip g) need:=(zip_thresholds r g need hb.1).mpr (by
    intro k hk
    have hh:=hn.2.1 k (by omega)
    omega)
  refine ⟨?_,?_⟩
  · obtain ⟨order,horder,he⟩:=indexed_pairs_exist caves r0 g0 (r.zip g) hs.1 hp
    refine ⟨order,horder,(indexed_works_iff caves r0 g0 order need hs.1 horder).mp ?_⟩
    rwa[←he]
  · intro power hpower
    obtain ⟨order,horder,hw⟩:=hpower
    have hwork:PairWorks (order.map (SummaryAt r0 g0)) power:=
      (indexed_works_iff caves r0 g0 order power hs.1 horder).mpr hw
    have he:r0.zip g0=(SumLib.Zrange 1 (Zlength caves+1)).map (SummaryAt r0 g0):=by
      rw[zip_one_indexed r0 g0 (by have:=hs.1.1;have:=hs.1.2.1;omega),hs.1.1]
    have hperm:(order.map (SummaryAt r0 g0)).Perm (r.zip g):=by
      apply (horder.map (SummaryAt r0 g0)).trans
      rwa[←he]
    have hsorted:(r.zip g).Pairwise (fun x y=>x.1≤y.1):=by
      apply sorted_pairs
      rw[List.map_fst_zip (by omega)]
      exact (mono_nondec_iff_increasing r).mpr hs.2.2
    have hgain:∀x∈r.zip g,0≤x.2:=by
      intro x hx
      have hm:x.2∈g:=by
        rw[←List.map_snd_zip (l₁:=r) (l₂:=g) (by omega)]
        exact List.mem_map_of_mem hx
      have hf:Forall (fun z:Int=>0≤z) g:=(Forall_Znth _ 0 g).mpr (by
        intro k hk
        have he:=hb.2.2 k (by rw[hb.1];exact hk)
        omega)
      exact hf.mem hm
    have htarget:=pair_sorted_permutation (r.zip g) _ power hsorted hgain hperm hwork
    have ht:=(zip_thresholds r g power hb.1).mp htarget
    rcases hn.2.2 with hz|⟨k,hk,hkn,heq⟩
    · have hk:0≤(0:Int) ∧ 0<Zlength r:=by have:=hin.1;omega
      have ht0:=ht 0 hk
      have hb0:=hb.2.2 0 hk
      have hem:ListLib.sum (sublist 0 0 g)=0:=by rfl
      rw[hem] at ht0
      omega
    · have hh:=ht k (by omega)
      omega

theorem nth_mem {A:Type} (l:List A) (i:Int) (d:A) (hi:0≤i ∧ i<Zlength l):Znth i l d∈l:=by
  have hn:i.toNat<l.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hi;omega
  rw[Znth,getD_in l d hn]
  exact List.getElem_mem hn
theorem summary_entry (caves:List (List Int)) (r g:List Int)
    (hin:CaveInputBounds caves) (hb:CaveSummaryBridge caves r g) (i:Int) (hi:0≤i ∧ i<Zlength caves):
    (1≤Znth i r 0 ∧ Znth i r 0≤1000000001) ∧ (1≤Znth i g 0 ∧ Znth i g 0≤100000):=by
  have hg:=hin.2.1 i hi
  have hr:=hb.2.2 i hi
  have hc:Znth i caves []∈caves:=nth_mem caves i [] hi
  have hall:Forall (fun z:Int=>1≤z ∧ z≤1000000000) caves.flatten:=(Forall_Znth _ 0 _).mpr hin.2.2.2
  have hmon:∀j,0≤j ∧ j<Zlength (Znth i caves []) → 1≤Znth j (Znth i caves []) 0 ∧ Znth j (Znth i caves []) 0≤1000000000:=by
    intro j hj
    exact hall.mem (List.mem_flatten.mpr ⟨Znth i caves [],hc,nth_mem _ j 0 hj⟩)
  have hfirst:=hmon 0 ⟨le_refl _,hg.1⟩
  have hu:=hr.2.1 0 ⟨le_refl _,hg.1⟩
  obtain ⟨j,hj,hjl,he⟩:=hr.2.2
  have hm:=hmon j ⟨hj,hjl⟩
  exact ⟨⟨by omega,by omega⟩,by rw[hr.1];omega⟩
theorem summary_gains (caves:List (List Int)) (r g:List Int) (hb:CaveSummaryBridge caves r g):
    g=caves.map Zlength:=by
  apply List.ext_getElem
  · simp only[List.length_map];have h:=hb.2.1;simp only[Zlength,Int.ofNat_eq_coe] at h;omega
  · intro k hk hk'
    have hki:0≤(k:Int) ∧ (k:Int)<Zlength caves:=by
      have h:=hb.2.1;simp only[Zlength,Int.ofNat_eq_coe] at h ⊢;omega
    have hg:=(hb.2.2 k hki).1
    have hkc:k<caves.length:=by simpa only[List.length_map] using hk'
    simpa only[Znth,Int.toNat_natCast,getD_in g 0 hk,getD_in caves [] hkc,List.getElem_map] using hg
theorem sum_lengths (caves:List (List Int)):(caves.map Zlength).sum=Zlength caves.flatten:=by
  induction caves with
  | nil => rfl
  | cons c cs ih =>
    simp only[List.map_cons,List.sum_cons,List.flatten_cons,Zlength_app,ih]
theorem summary_bounds (caves:List (List Int)) (r0 g0 r g:List Int)
    (hin:CaveInputBounds caves) (hb:CaveSummaryBridge caves r0 g0)
    (hp:ParallelPermutation r0 g0 r g) (hl:Zlength r=Zlength g):CaveSummaryBounds r g:=by
  have hl0:r0.length=g0.length:=by have:=hb.1;have:=hb.2.1;simp only[Zlength,Int.ofNat_eq_coe] at *;omega
  have hln:r.length=g.length:=by simpa only[Zlength,Int.ofNat_eq_coe,Int.natCast_inj] using hl
  have hgperm:g0.Perm g:=by
    have h:=hp.map Prod.snd
    rwa[List.map_snd_zip (by omega),List.map_snd_zip (by omega)] at h
  have hsum:ListLib.sum g=Zlength caves.flatten:=by
    rw[sum_eq,←hgperm.sum_eq,summary_gains caves r0 g0 hb,sum_lengths]
  refine ⟨hl,⟨by rw[hsum];exact Zlength_nonneg _,by rw[hsum];exact hin.2.2.1⟩,?_⟩
  have hall:Forall (fun p:Int×Int=>(1≤p.1 ∧ p.1≤1000000001) ∧ (1≤p.2 ∧ p.2≤100000)) (r0.zip g0):=by
    apply (Forall_Znth _ (0,0) _).mpr
    intro i hi
    have hi0:0≤i ∧ i<Zlength r0:=by
      simp only[Zlength,Int.ofNat_eq_coe,List.length_zip,hl0,Nat.min_self] at hi ⊢;exact hi
    rw[zip_get r0 g0 i 0 0 (by simp only[Zlength,hl0]) hi0]
    exact summary_entry caves r0 g0 hin hb i (by rw[←hb.1];exact hi0)
  intro i hi
  have hmem:(Znth i r 0,Znth i g 0)∈r.zip g:=by
    rw[←zip_get r g i 0 0 hl hi]
    apply nth_mem
    simpa only[Zlength,Int.ofNat_eq_coe,List.length_zip,hln,Nat.min_self] using hi
  exact hall.mem (hp.mem_iff.mpr hmem)
theorem sum_prefix_step (g:List Int) (i:Int) (hi:0≤i ∧ i<Zlength g):
    ListLib.sum (sublist 0 (i+1) g)=ListLib.sum (sublist 0 i g)+Znth i g 0:=by
  rw[sublist_split 0 (i+1) i g (by omega) (by omega)]
  rw[sum_eq,List.sum_append,sublist_single 0 i g hi,sum_eq,List.sum_singleton]
theorem sum_prefix_bounds (r g:List Int) (hb:CaveSummaryBounds r g) (i:Int):
    0≤ListLib.sum (sublist 0 i g) ∧ ListLib.sum (sublist 0 i g)≤100000:=by
  have hf:∀x∈g,0≤x:=by
    have hall:Forall (fun x:Int=>0≤x) g:=(Forall_Znth _ 0 g).mpr (by
      intro k hk;have h:=hb.2.2 k (by rw[hb.1];exact hk);omega)
    exact fun x hx=>hall.mem hx
  have hsum:∀l:List Int,(∀x∈l,0≤x) → ∀n,0≤(l.take n).sum ∧ (l.take n).sum≤l.sum:=by
    intro l hl n
    have ht:∀x∈l.take n,0≤x:=fun x hx=>hl x (List.mem_of_mem_take hx)
    have hd:∀x∈l.drop n,0≤x:=fun x hx=>hl x (List.mem_of_mem_drop hx)
    have nonneg:∀xs:List Int,(∀x∈xs,0≤x) → 0≤xs.sum:=by
      intro xs
      induction xs with
      | nil => intro _;exact le_refl _
      | cons x xs ih =>
        intro hx
        exact add_nonneg (hx x (List.mem_cons_self ..)) (ih (fun y hy=>hx y (List.mem_cons_of_mem x hy)))
    have ht0:=nonneg _ ht
    have hd0:=nonneg _ hd
    have he: (l.take n).sum+(l.drop n).sum=l.sum:=by rw[←List.sum_append,List.take_append_drop]
    exact ⟨ht0,by omega⟩
  have hh:=hsum g hf i.toNat
  have ht:=hb.2.1.2
  simpa only[sublist,Int.toNat_zero,List.drop_zero,sum_eq] using And.intro hh.1 (le_trans hh.2 (by simpa only[sum_eq] using ht))

theorem sub_len {A:Type} (l:List A) (lo hi:Int) (h:0≤lo ∧ lo≤hi ∧ hi≤Zlength l):
    Zlength (sublist lo hi l)=hi-lo:=by
  simp only[sublist,Zlength,Int.ofNat_eq_coe,List.length_drop,List.length_take]
  simp only[Zlength,Int.ofNat_eq_coe] at h
  omega
theorem ext_Znth {A:Type} (l r:List A) (d:A) (hl:Zlength l=Zlength r)
    (he:∀i,0≤i ∧ i<Zlength l → Znth i l d=Znth i r d):l=r:=by
  apply List.ext_getElem
  · simpa only[Zlength,Int.ofNat_eq_coe,Int.natCast_inj] using hl
  · intro k hk hkr
    have h:=he k ⟨by omega,by simp only[Zlength,Int.ofNat_eq_coe];omega⟩
    simpa only[Znth,Int.toNat_natCast,getD_in l d hk,getD_in r d hkr] using h
theorem swap_suffix {A:Type} (l:List A) (i j lo hi:Int) (d:A)
    (hi':0≤i ∧ i<lo) (hj:0≤j ∧ j<lo) (hb:0≤lo ∧ lo≤hi ∧ hi≤Zlength l):
    sublist lo hi (swapAt l i j d)=sublist lo hi l:=by
  have hs:Zlength (swapAt l i j d)=Zlength l:=swap_length l i j d
  apply ext_Znth _ _ d
  · rw[sub_len _ lo hi (by omega),sub_len l lo hi hb]
  · intro k hk
    rw[sub_len _ lo hi (by omega)] at hk
    rw[Znth_sublist d lo k hi _ hb.1 (by omega),Znth_sublist d lo k hi _ hb.1 (by omega)]
    exact swap_get_other l i j (k+lo) d (by omega) (by omega) (by omega) (by omega) (by omega)
theorem sub_sorted_iff (r:List Int) (lo hi:Int) (hb:0≤lo ∧ lo≤hi ∧ hi≤Zlength r):
    ListLib.increasing (sublist lo hi r) ↔
      ∀i j,lo≤i → i≤j → j<hi → Znth i r 0≤Znth j r 0:=by
  rw[←mono_nondec_iff_increasing]
  constructor
  · intro h i j hi' hij hj
    have hh:=h (i-lo) (j-lo) (by omega) (by omega) (by rw[sub_len r lo hi hb];omega)
    rw[Znth_sublist 0 lo (i-lo) hi r hb.1 (by omega),Znth_sublist 0 lo (j-lo) hi r hb.1 (by omega)] at hh
    simpa only[Int.sub_add_cancel] using hh
  · intro h i j hi' hij hj
    rw[sub_len r lo hi hb] at hj
    rw[Znth_sublist 0 lo i hi r hb.1 (by omega),Znth_sublist 0 lo j hi r hb.1 (by omega)]
    exact h (i+lo) (j+lo) (by omega) (by omega) (by omega)
theorem heap_extract (r0 g0 r g:List Int) (hi:Int) (hb:1≤hi ∧ hi<Zlength r)
    (hs:HeapSortState r0 g0 r g hi):
    HeapOrderedExceptAtFrom (swapAt r 0 hi 0) 0 (hi-1) 0 ∧
    ListLib.increasing (sublist hi (Zlength r) (swapAt r 0 hi 0)) ∧
    (∀p q,0≤p ∧ p<hi → hi≤q ∧ q<Zlength r →
      Znth p (swapAt r 0 hi 0) 0≤Znth q (swapAt r 0 hi 0) 0):=by
  have h0:0≤(0:Int) ∧ 0<Zlength r:=by omega
  have hhi:0≤hi ∧ hi<Zlength r:=by omega
  have hleft:=swap_get_left r 0 hi 0 h0 hhi (by omega)
  have hright:=swap_get_right r 0 hi 0 hhi
  have hother:=fun k hk hkn=>swap_get_other r 0 hi k 0 h0 hhi hk hkn
  have hsort:=(sub_sorted_iff r (hi+1) (Zlength r) (by omega)).mp hs.2.2.2.2.1
  have hcross:∀p q,0≤p ∧ p<hi → hi≤q ∧ q<Zlength r →
      Znth p (swapAt r 0 hi 0) 0≤Znth q (swapAt r 0 hi 0) 0:=by
    intro p q hp hq
    by_cases hqe:q=hi
    · subst q;rw[hright]
      by_cases hpz:p=0
      · subst p;rw[hleft];exact heap_root_max r hi hs.2.2.2.1 hi (by omega)
      · rw[hother p (by omega) hpz (by omega)]
        exact heap_root_max r hi hs.2.2.2.1 p (by omega)
    · rw[hother q (by omega) (by omega) hqe]
      by_cases hpz:p=0
      · subst p;rw[hleft];exact hs.2.2.2.2.2 hi q (by omega) (by omega)
      · rw[hother p (by omega) hpz (by omega)]
        exact hs.2.2.2.2.2 p q (by omega) (by omega)
  refine ⟨?_,?_,hcross⟩
  · intro c hc hlo hne
    have hp:=parent_bounds c hc.1
    rw[hother c (by omega) (by omega) (by omega),hother ((c-1)/2) (by omega) hne (by omega)]
    exact hs.2.2.2.1 c (by omega) hlo
  · apply (sub_sorted_iff _ hi (Zlength r) (by rw[swap_length];omega)).mpr
    intro i j hi' hij hj
    by_cases he:i=j
    · subst i;exact le_refl _
    · by_cases hie:i=hi
      · subst i;rw[hright,hother j (by omega) (by omega) (by omega)]
        exact hs.2.2.2.2.2 0 j (by omega) (by omega)
      · rw[hother i (by omega) (by omega) hie,hother j (by omega) (by omega) (by omega)]
        exact hsort i j (by omega) hij hj

theorem cross_after_perm (r s:List Int) (hi:Int)
    (hlen:Zlength r=Zlength s) (hb:0≤hi ∧ hi≤Zlength r) (hp:r.Perm s)
    (hs:sublist hi (Zlength s) s=sublist hi (Zlength r) r)
    (hc:∀p q,0≤p ∧ p<hi → hi≤q ∧ q<Zlength r → Znth p r 0≤Znth q r 0):
    ∀p q,0≤p ∧ p<hi → hi≤q ∧ q<Zlength s → Znth p s 0≤Znth q s 0:=by
  have hr:r=sublist 0 hi r++sublist hi (Zlength r) r:=by
    rw[←sublist_split 0 (Zlength r) hi r (by omega) (by omega),sublist_self _ _ rfl]
  have hsfull:s=sublist 0 hi s++sublist hi (Zlength s) s:=by
    rw[←sublist_split 0 (Zlength s) hi s (by omega) (by omega),sublist_self _ _ rfl]
  have hpre:(sublist 0 hi r).Perm (sublist 0 hi s):=by
    have hpp: (sublist 0 hi r++sublist hi (Zlength r) r).Perm (sublist 0 hi s++sublist hi (Zlength s) s):=by
      rw[←hr,←hsfull];exact hp
    rw[hs] at hpp
    exact (List.perm_append_right_iff _).mp hpp
  intro p q hpb hqb
  have he:Znth q s 0=Znth q r 0:=by
    have h:=congrArg (fun l=>Znth (q-hi) l 0) hs
    change Znth (q-hi) (sublist hi (Zlength s) s) 0=Znth (q-hi) (sublist hi (Zlength r) r) 0 at h
    rw[Znth_sublist 0 hi (q-hi) (Zlength s) s hb.1 (by omega),
      Znth_sublist 0 hi (q-hi) (Zlength r) r hb.1 (by omega)] at h
    simpa only[Int.sub_add_cancel] using h
  have hall:Forall (fun x=>x≤Znth q r 0) (sublist 0 hi r):=(Forall_Znth _ 0 _).mpr (by
    intro k hk
    rw[sub_len r 0 hi (by omega)] at hk
    rw[Znth_sublist 0 0 k hi r (by omega) (by omega),Int.add_zero]
    exact hc k q (by omega) (by omega))
  have hmem:Znth p s 0∈sublist 0 hi s:=by
    have hm:=nth_mem (sublist 0 hi s) p 0 (by rw[sub_len s 0 hi (by omega)];omega)
    simpa only[Znth_sublist 0 0 p hi s (by omega) (by omega),Int.add_zero] using hm
  rw[he]
  exact hall.mem (hpre.mem_iff.mpr hmem)
theorem heap_after_sift (r0 g0 r g s t:List Int) (hi:Int)
    (hr0:Zlength r=Zlength r0) (hg0:Zlength g=Zlength g0)
    (hrg:Zlength r=Zlength g) (hsr:Zlength s=Zlength r) (htg:Zlength t=Zlength g)
    (hb:1≤hi ∧ hi≤Zlength r) (hp0:ParallelPermutation r0 g0 r g)
    (hp:ParallelPermutation r g s t) (hh:HeapParentsFrom s 0 (hi-1))
    (hs:sublist hi (Zlength s) s=sublist hi (Zlength r) r)
    (hsort:ListLib.increasing (sublist hi (Zlength r) r))
    (hc:∀p q,0≤p ∧ p<hi → hi≤q ∧ q<Zlength r → Znth p r 0≤Znth q r 0):
    HeapSortState r0 g0 s t (hi-1):=by
  have hlr:r.length=g.length:=by simpa only[Zlength,Int.ofNat_eq_coe,Int.natCast_inj] using hrg
  have hls:s.length=t.length:=by simp only[Zlength,Int.ofNat_eq_coe] at hsr htg hrg;omega
  have hpr:r.Perm s:=by
    have h:=hp.map Prod.fst
    rwa[List.map_fst_zip (by omega),List.map_fst_zip (by omega)] at h
  refine ⟨hsr.trans hr0,htg.trans hg0,hp0.trans hp,hh,?_,?_⟩
  · rw[Int.sub_add_cancel,hs];exact hsort
  · intro p q hpb hqb
    exact cross_after_perm r s hi hsr.symm (by omega) hpr hs hc p q (by omega) (by omega)
theorem heap_finish (r0 g0 r g:List Int) (hs:HeapSortState r0 g0 r g 0):ListLib.increasing r:=by
  apply (mono_nondec_iff_increasing r).mp
  intro i j hi hij hj
  by_cases he:i=j
  · subst i;exact le_refl _
  · by_cases hz:i=0
    · subst i;exact hs.2.2.2.2.2 0 j (by omega) (by omega)
    · have hsuf:=hs.2.2.2.2.1
      change ListLib.increasing (sublist 1 (Zlength r) r) at hsuf
      exact (sub_sorted_iff r 1 (Zlength r) (by omega)).mp hsuf i j (by omega) hij hj

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P032_1561C_deep_down_below_lib
