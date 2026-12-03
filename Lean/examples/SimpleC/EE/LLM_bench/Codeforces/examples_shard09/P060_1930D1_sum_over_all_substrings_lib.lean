import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import MaxMinLib.MaxMin
import Mathlib.Data.List.Pairwise
import Mathlib.Data.List.Sort
import Mathlib.Data.List.Perm.Subperm
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib
open AUXLib MaxMinLib
set_option maxHeartbeats 600000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

def Count (x:Int) (xs:List Int):Int:=xs.count x

def Mode (c:Int) (q:List Int) (l r:Int):Prop:=0≤l ∧ l<r ∧ r≤Zlength q ∧ (r-l+1)/2≤Count c (sublist l r q)
def PGood (p q:List Int):Prop:=Zlength q=Zlength p ∧ Forall (fun c=>c=48 ∨ c=49) q ∧
  ∀i,0≤i ∧ i<Zlength p → ∃l r,l≤i ∧ i<r ∧ Mode (Znth i p 0) q l r

def FValue (p:List Int) (v:Int):Prop:=min_value_of_subset (·≤·) (fun w=>∃q,PGood p q ∧ w=Count 49 q) (fun x=>x) v

noncomputable def sumRange (lo hi:Int) (f:Int → Int):Int:=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi+1) f

def Spec (s:List Int) (out:Int):Prop:=∃f:Int → Int → Int,
  (∀i j,(0≤i ∧ i<j) ∧ j≤Zlength s → FValue (sublist i j s) (f i j)) ∧
  out=sumRange 0 (Zlength s-1) (fun i=>sumRange (i+1) (Zlength s) (fun j=>f i j))

def CompletedRows (s:List Int) (upto total:Int):Prop:=∃f:Int → Int → Int,
  (∀i j,0≤i ∧ i<upto → i<j ∧ j≤Zlength s → FValue (sublist i j s) (f i j)) ∧
  total=sumRange 0 (upto-1) (fun i=>sumRange (i+1) (Zlength s) (fun j=>f i j))

def CurrentRow (s:List Int) (left upto total:Int):Prop:=∃f:Int → Int,
  (∀right,left<right ∧ right≤upto → FValue (sublist left right s) (f right)) ∧ total=sumRange (left+1) upto f

def ThreeSeparated (ps:List Int):Prop:=ps.Pairwise (fun x y=>x+3≤y)
def CoveredBy (ps:List Int) (q:Int):Prop:=∃p,p∈ps ∧ p≤q ∧ q≤p+2

def PrefixCoverSummary (s:List Int) (left upto cover count:Int):Prop:=
  (left≤upto ∧ upto≤Zlength s) ∧ ∃ps:List Int,Zlength ps=count ∧
  Forall (fun p=>(left≤p ∧ p<upto) ∧ Znth p s 0=49) ps ∧ ThreeSeparated ps ∧
  (∀q,left≤q ∧ q<upto → Znth q s 0=49 → CoveredBy ps q) ∧
  ((ps=[] ∧ cover=left-1) ∨ ∃pre last,ps=pre++[last] ∧ cover=last+2) ∧
  (left<upto → FValue (sublist left upto s) count)

theorem count_bounds (x:Int) (xs:List Int):0≤Count x xs ∧ Count x xs≤Zlength xs:=by
  have hh:xs.count x≤xs.length:=List.count_le_length
  change 0≤(xs.count x:Int) ∧ (xs.count x:Int)≤(xs.length:Int)
  omega

theorem count_append (x:Int) (xs ys:List Int):Count x (xs++ys)=Count x xs+Count x ys:=by
  unfold Count
  rw[List.count_append]
  omega

theorem slice_length (xs:List Int) (l r:Int) (hl:0≤l ∧ l≤r) (hr:r≤Zlength xs):Zlength (sublist l r xs)=r-l:=ListLib.Zlength_sublist l r xs hl hr

theorem count_slice_bounds (x:Int) (xs:List Int) (l r:Int) (hl:0≤l ∧ l≤r) (hr:r≤Zlength xs):
    0≤Count x (sublist l r xs) ∧ Count x (sublist l r xs)≤r-l:=by
  have hh:=count_bounds x (sublist l r xs)
  rw[slice_length xs l r hl hr] at hh
  exact hh

theorem count_slice_split (x:Int) (xs:List Int) (l m r:Int) (hl:0≤l ∧ l≤m) (hr:m≤r ∧ r≤Zlength xs):
    Count x (sublist l r xs)=Count x (sublist l m xs)+Count x (sublist m r xs):=by
  rw[sublist_split l r m xs hl hr,count_append]

theorem mode_density (q:List Int) (l r:Int) (hm:Mode 49 q l r):r-l≤2*Count 49 (sublist l r q):=by
  obtain ⟨hl,hlr,hr,hcount⟩:=hm
  omega

def RightDensitySlack (q:List Int) (l r:Int):Prop:=
  (0≤l ∧ l<r) ∧ r≤Zlength q ∧ 0≤3*Count 49 (sublist l r q)-(r-l) ∧
  ∀start,l≤start ∧ start≤r → 2*Count 49 (sublist start r q)-(r-start)≤3*Count 49 (sublist l r q)-(r-l)

theorem mode_slack (q:List Int) (l r:Int) (hm:Mode 49 q l r):RightDensitySlack q l r:=by
  have hd:=mode_density q l r hm
  obtain ⟨hl,hlr,hr,hmode⟩:=hm
  have hc:=count_bounds 49 (sublist l r q)
  refine ⟨⟨hl,hlr⟩,hr,by omega,?_⟩
  intro start hs
  have hsplit:=count_slice_split 49 q l start r (by omega) (by omega)
  have hp:=count_bounds 49 (sublist l start q)
  have ht:=count_slice_bounds 49 q start r (by omega) hr
  omega

theorem slack_extend (q:List Int) (l r a b:Int) (hc:RightDensitySlack q l r)
    (he:l≤a ∧ a<r ∧ r<b) (hm:Mode 49 q a b):RightDensitySlack q l b:=by
  have hd:=mode_density q a b hm
  obtain ⟨hl,hr,hslack,hsuffix⟩:=hc
  obtain ⟨ha,hab,hb,hmode⟩:=hm
  have htotal:=count_slice_split 49 q l r b (by omega) (by omega)
  have hinterval:=count_slice_split 49 q a r b (by omega) (by omega)
  have hbalance:=hsuffix a (by omega)
  have htail:=count_bounds 49 (sublist r b q)
  refine ⟨⟨hl.1,by omega⟩,hb,by omega,?_⟩
  intro start hs
  by_cases hbefore:start<r
  · have hold:=hsuffix start (by omega)
    have hsplit:=count_slice_split 49 q start r b (by omega) (by omega)
    omega
  · have hsplit:=count_slice_split 49 q r start b (by omega) (by omega)
    have hprefix:=count_bounds 49 (sublist r start q)
    have hsuffixlen:=count_slice_bounds 49 q start b (by omega) hb
    omega

theorem separated_span (ps:List Int) (l r:Int) (hsep:ThreeSeparated ps) (hinside:∀x,x∈ps → l≤x ∧ x<r):
    3*Zlength ps-2≤r-l ∨ ps=[]:=by
  induction ps generalizing l with
  | nil=>exact Or.inr rfl
  | cons x xs ih=>
    have hx:=hinside x List.mem_cons_self
    obtain ⟨hafter,hsep⟩:=List.pairwise_cons.mp hsep
    have htail:=ih (x+3) hsep (by intro y hy;exact ⟨hafter y hy,(hinside y (List.mem_cons.mpr (Or.inr hy))).2⟩)
    left
    rw[Zlength_cons]
    rcases htail with htail|rfl
    · omega
    · change 3*(1+0)-2≤r-l
      omega

theorem slack_packing (q ps:List Int) (l r:Int) (hc:RightDensitySlack q l r) (hs:ThreeSeparated ps)
    (hi:∀x,x∈ps → l≤x ∧ x<r):Zlength ps≤Count 49 (sublist l r q):=by
  have hp:=separated_span ps l r hs hi
  have hn:=count_bounds 49 (sublist l r q)
  rcases hp with hp|rfl
  · obtain ⟨hl,hr,hslack,hsuffix⟩:=hc
    omega
  · exact hn.1

abbrev Interval:=Int×Int
def IntervalModes (q:List Int) (intervals:List Interval):Prop:=∀ab,ab∈intervals → Mode 49 q ab.1 ab.2
def IntervalCover (ps:List Int) (intervals:List Interval):Prop:=∀x,x∈ps → ∃ab,ab∈intervals ∧ ab.1≤x ∧ x<ab.2

theorem count_suffix_mono (q:List Int) (l r:Int) (hb:0≤l ∧ l≤r ∧ r≤Zlength q):
    Count 49 (sublist r (Zlength q) q)≤Count 49 (sublist l (Zlength q) q):=by
  have hh:=count_slice_split 49 q l r (Zlength q) (by omega) (by omega)
  have hn:=count_bounds 49 (sublist l r q)
  omega

theorem count_suffix_le (q:List Int) (l:Int) (hl:0≤l ∧ l≤Zlength q):Count 49 (sublist l (Zlength q) q)≤Count 49 q:=by
  have hh:=count_suffix_mono q 0 l (by omega)
  rw[sublist_self q (Zlength q) rfl] at hh
  exact hh

theorem band_packing (q:List Int) (intervals:List Interval)
    (hsort:intervals.Pairwise (fun a b=>a.1≤b.1)) (hm:IntervalModes q intervals)
    (l r:Int) (hc:RightDensitySlack q l r) (hl:∀ab,ab∈intervals → l≤ab.1)
    (ps:List Int) (hsep:ThreeSeparated ps)
    (hcover:∀x,x∈ps → (l≤x ∧ x<r) ∨ ∃ab,ab∈intervals ∧ ab.1≤x ∧ x<ab.2):
    Zlength ps≤Count 49 (sublist l (Zlength q) q):=by
  induction intervals generalizing l r ps with
  | nil=>
    have hh:=slack_packing q ps l r hc hsep (by
      intro x hx
      rcases hcover x hx with hi|⟨ab,hab,hi⟩
      · exact hi
      · exact False.elim (List.not_mem_nil hab))
    have hsplit:=count_slice_split 49 q l r (Zlength q) (by have hb:=hc.1;omega) (by have hb:=hc.2.1;omega)
    have hn:=count_bounds 49 (sublist r (Zlength q) q)
    omega
  | cons ab rest ih=>
    obtain ⟨hleft,hordered⟩:=List.pairwise_cons.mp hsort
    have hab:=hm ab List.mem_cons_self
    have hrest:IntervalModes q rest:=by intro b hb;exact hm b (List.mem_cons.mpr (Or.inr hb))
    have hlab:=hl ab List.mem_cons_self
    have hlrest:∀b,b∈rest → l≤b.1:=by intro b hb;exact hl b (List.mem_cons.mpr (Or.inr hb))
    by_cases hover:ab.1<r
    · by_cases hwithin:ab.2≤r
      · apply ih hordered hrest l r hc hlrest ps hsep
        intro x hx
        rcases hcover x hx with hi|⟨b,hb,hi⟩
        · exact Or.inl hi
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact Or.inl (by omega)
          · exact Or.inr ⟨b,hb,hi⟩
      · have hnew:=slack_extend q l r ab.1 ab.2 hc (by omega) hab
        apply ih hordered hrest l ab.2 hnew hlrest ps hsep
        intro x hx
        rcases hcover x hx with hi|⟨b,hb,hi⟩
        · exact Or.inl (by omega)
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact Or.inl (by omega)
          · exact Or.inr ⟨b,hb,hi⟩
    · let before:=ps.filter (fun x=>decide (x<r))
      let after:=ps.filter (fun x=>!(decide (x<r)))
      have hbefore:Zlength before≤Count 49 (sublist l r q):=by
        apply slack_packing q before l r hc (hsep.filter _)
        intro x hx
        have hx':x∈ps ∧ x<r:=by simpa only[before,List.mem_filter,decide_eq_true_eq] using hx
        rcases hcover x hx'.1 with hi|⟨b,hb,hi⟩
        · exact hi
        · rcases List.mem_cons.mp hb with rfl|hb
          · omega
          · have hh:=hleft b hb;omega
      have hafter:Zlength after≤Count 49 (sublist ab.1 (Zlength q) q):=by
        apply ih hordered hrest ab.1 ab.2 (mode_slack q ab.1 ab.2 hab) hleft after (hsep.filter _)
        intro x hx
        have hx':x∈ps ∧ ¬x<r:=by simpa only[after,List.mem_filter,Bool.not_eq_true_eq_eq_false,decide_eq_false_iff_not] using hx
        rcases hcover x hx'.1 with hi|⟨b,hb,hi⟩
        · omega
        · rcases List.mem_cons.mp hb with rfl|hb
          · exact Or.inl hi
          · exact Or.inr ⟨b,hb,hi⟩
      have hlen:Zlength ps=Zlength before+Zlength after:=by
        have hh:=List.length_eq_length_filter_add (l:=ps) (fun x=>decide (x<r))
        dsimp only[Zlength,before,after]
        simpa only[Int.ofNat_add] using congrArg Int.ofNat hh
      have hmono:=count_suffix_mono q r ab.1 (by obtain ⟨ha,hab,hb,hmode⟩:=hab;have hbounds:=hc.1;omega)
      have hsplit:=count_slice_split 49 q l r (Zlength q) (by have hb:=hc.1;omega) (by have hb:=hc.2.1;omega)
      omega

theorem interval_family (q ps:List Int) (hw:∀x,x∈ps → ∃l r,l≤x ∧ x<r ∧ Mode 49 q l r):
    ∃intervals:List Interval,IntervalModes q intervals ∧ IntervalCover ps intervals:=by
  induction ps with
  | nil=>exact ⟨[],by intro ab h;exact False.elim (List.not_mem_nil h),by intro x h;exact False.elim (List.not_mem_nil h)⟩
  | cons x xs ih=>
    obtain ⟨l,r,hx,hr,hm⟩:=hw x List.mem_cons_self
    obtain ⟨intervals,hmodes,hcover⟩:=ih (by intro y hy;exact hw y (List.mem_cons.mpr (Or.inr hy)))
    refine ⟨(l,r)::intervals,?_,?_⟩
    · intro ab hab
      rcases List.mem_cons.mp hab with rfl|hab
      · exact hm
      · exact hmodes ab hab
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact ⟨(l,r),List.mem_cons_self,hx,hr⟩
      · obtain ⟨ab,hab,hl,hr⟩:=hcover y hy
        exact ⟨ab,List.mem_cons.mpr (Or.inr hab),hl,hr⟩

theorem interval_packing (q ps:List Int) (hs:ThreeSeparated ps)
    (hw:∀x,x∈ps → ∃l r,l≤x ∧ x<r ∧ Mode 49 q l r):Zlength ps≤Count 49 q:=by
  obtain ⟨intervals,hmodes,hcover⟩:=interval_family q ps hw
  let cmp:Interval → Interval → Bool:=fun a b=>decide (a.1≤b.1)
  let ordered:=intervals.mergeSort cmp
  have hsort:ordered.Pairwise (fun a b=>a.1≤b.1):=by
    have hh:=List.sorted_mergeSort (le:=cmp)
      (by intro a b c hab hbc;simpa only[cmp,decide_eq_true_eq] using (show a.1≤c.1 from by have ha: a.1≤b.1:=of_decide_eq_true hab;have hb:b.1≤c.1:=of_decide_eq_true hbc;omega))
      (by intro a b;simp only[cmp,Bool.or_eq_true,decide_eq_true_eq];omega) intervals
    simpa only[cmp,decide_eq_true_eq] using hh
  have hm:IntervalModes q ordered:=by
    intro ab hab
    exact hmodes ab (List.mem_mergeSort.mp hab)
  have hc:IntervalCover ps ordered:=by
    intro x hx
    obtain ⟨ab,hab,hl,hr⟩:=hcover x hx
    exact ⟨ab,List.mem_mergeSort.mpr hab,hl,hr⟩
  cases ho:ordered with
  | nil=>
    rw[ho] at hc
    have he:ps=[]:=by
      cases ps with
      | nil=>rfl
      | cons x xs=>obtain ⟨ab,hab,hi⟩:=hc x List.mem_cons_self;exact False.elim (List.not_mem_nil hab)
    rw[he]
    exact (count_bounds 49 q).1
  | cons ab rest=>
    rw[ho] at hc hm hsort
    obtain ⟨hfirst,hrest⟩:=List.pairwise_cons.mp hsort
    have hmode:=hm ab List.mem_cons_self
    have hh:=band_packing q rest hrest (by intro b hb;exact hm b (List.mem_cons.mpr (Or.inr hb)))
      ab.1 ab.2 (mode_slack q ab.1 ab.2 hmode) hfirst ps hs (by
        intro x hx
        obtain ⟨b,hb,hi⟩:=hc x hx
        rcases List.mem_cons.mp hb with rfl|hb
        · exact Or.inl hi
        · exact Or.inr ⟨b,hb,hi⟩)
    exact hh.trans (count_suffix_le q ab.1 (by obtain ⟨hl,hlr,hr,hcount⟩:=hmode;omega))

theorem pgood_lower (p q ps:List Int) (hq:PGood p q) (hs:ThreeSeparated ps)
    (hp:∀x,x∈ps → (0≤x ∧ x<Zlength p) ∧ Znth x p 0=49):Zlength ps≤Count 49 q:=by
  apply interval_packing q ps hs
  intro x hx
  obtain ⟨hi,hbit⟩:=hp x hx
  obtain ⟨l,r,hl,hr,hm⟩:=hq.2.2 x hi
  rw[hbit] at hm
  exact ⟨l,r,hl,hr,hm⟩

def CanonicalRep (n x:Int):Int:=min (x+1) (n-1)
def CanonicalReps (n:Int) (ps:List Int):List Int:=ps.map (CanonicalRep n)
noncomputable def CanonicalOutput (n:Int) (ps:List Int):List Int:=
  (SumLib.Zrange 0 n).map (fun i=>if i∈CanonicalReps n ps then 49 else 48)

theorem range_aux_length (lo:Int) (n:Nat):Zlength (SumLib.Zrange_aux lo n)=n:=by
  induction n generalizing lo with
  | zero=>rfl
  | succ n ih=>rw[SumLib.Zrange_aux,Zlength_cons,ih];omega

theorem range_length (lo hi:Int) (h:lo≤hi):Zlength (SumLib.Zrange lo hi)=hi-lo:=by
  rw[SumLib.Zrange,range_aux_length]
  omega

theorem range_aux_nth (lo:Int) (k:Nat) (i:Int) (hi:0≤i ∧ i<(k:Int)):Znth i (SumLib.Zrange_aux lo k) 0=lo+i:=by
  induction k generalizing lo i with
  | zero=>omega
  | succ k ih=>
    rw[SumLib.Zrange_aux]
    by_cases hz:i=0
    · subst i;change lo=lo+0;omega
    · rw[Znth_cons 0 i lo (SumLib.Zrange_aux (lo+1) k) (by omega),ih (lo+1) (i-1) (by omega)]
      omega

theorem nth_map {A B:Type} (f:A → B) (xs:List A) (i:Int) (d:A) (d':B) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs.map f) d'=f (Znth i xs d):=ListLib.Znth_map f xs i d d' hi

theorem canonical_length (n:Int) (ps:List Int) (hn:0≤n):Zlength (CanonicalOutput n ps)=n:=by
  unfold CanonicalOutput
  have hl:=range_length 0 n hn
  change Int.ofNat ((SumLib.Zrange 0 n).map _).length=n
  rw[List.length_map]
  simpa only[Int.sub_zero] using hl

theorem canonical_read (n i:Int) (ps:List Int) (hi:0≤i ∧ i<n):
    Znth i (CanonicalOutput n ps) 0=if i∈CanonicalReps n ps then 49 else 48:=by
  have hl:Zlength (SumLib.Zrange 0 n)=n:=by rw[range_length 0 n (by omega)];omega
  unfold CanonicalOutput
  rw[nth_map _ _ i 0 0 (by omega)]
  have hh:Znth i (SumLib.Zrange 0 n) 0=i:=by
    change Znth i (SumLib.Zrange_aux 0 (n-0).toNat) 0=i
    rw[range_aux_nth 0 (n-0).toNat i (by omega),Int.zero_add]
  rw[hh]

theorem canonical_binary (n:Int) (ps:List Int):Forall (fun x=>x=48 ∨ x=49) (CanonicalOutput n ps):=by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hx
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem separated_pair (ps:List Int) (hs:ThreeSeparated ps) (x y:Int) (hx:x∈ps) (hy:y∈ps):
    x=y ∨ x+3≤y ∨ y+3≤x:=by
  induction ps with
  | nil=>exact False.elim (List.not_mem_nil hx)
  | cons a xs ih=>
    obtain ⟨hfirst,htail⟩:=List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hx with hxa|hxt
    · rcases List.mem_cons.mp hy with hya|hyt
      · exact Or.inl (hxa.trans hya.symm)
      · have hh:=hfirst y hyt;exact Or.inr (Or.inl (by omega))
    · rcases List.mem_cons.mp hy with hya|hyt
      · have hh:=hfirst x hxt;exact Or.inr (Or.inr (by omega))
      · exact ih htail hxt hyt

theorem rep_bounds (n x:Int) (hx:0≤x ∧ x<n):0≤CanonicalRep n x ∧ CanonicalRep n x<n:=by
  unfold CanonicalRep
  by_cases hh:x+1≤n-1
  · rw[min_eq_left hh];omega
  · rw[min_eq_right (by omega)];omega

theorem selected_not_rep (n:Int) (ps:List Int) (hs:ThreeSeparated ps) (a:Int) (ha:a∈ps) (hb:a<n-1):a∉CanonicalReps n ps:=by
  intro hrep
  obtain ⟨b,hbmem,he⟩:=List.mem_map.mp hrep
  have hpair:=separated_pair ps hs a b ha hbmem
  unfold CanonicalRep at he
  by_cases hh:b+1≤n-1
  · rw[min_eq_left hh] at he
    omega
  · rw[min_eq_right (by omega)] at he
    omega

theorem count_map_members (indices reps:List Int):
    Count 49 (indices.map (fun i=>if i∈reps then 49 else 48))=Zlength (indices.filter (fun i=>decide (i∈reps))):=by
  induction indices with
  | nil=>rfl
  | cons i indices ih=>
    by_cases hi:i∈reps
    · simp only[List.map_cons,if_pos hi,List.filter_cons,hi,decide_true,if_true,Zlength_cons]
      change ((List.count 49 (49::indices.map (fun i=>if i∈reps then 49 else 48))):Int)=Zlength (indices.filter (fun i=>decide (i∈reps)))+1
      rw[List.count_cons]
      norm_num only
      change Count 49 (indices.map (fun i=>if i∈reps then 49 else 48))+1=Zlength (indices.filter (fun i=>decide (i∈reps)))+1
      omega
    · simp only[List.map_cons,if_neg hi,List.filter_cons,hi,decide_false,Bool.false_eq_true,if_false]
      change ((List.count 49 (48::indices.map (fun i=>if i∈reps then 49 else 48))):Int)=Zlength (indices.filter (fun i=>decide (i∈reps)))
      rw[List.count_cons]
      norm_num only
      exact ih

theorem canonical_count_bound (n:Int) (ps:List Int):Count 49 (CanonicalOutput n ps)≤Zlength ps:=by
  rw[CanonicalOutput,count_map_members]
  have hnodup:= (SumLib.NoDup_Zrange 0 n).filter (fun i=>decide (i∈CanonicalReps n ps))
  have hsub: (SumLib.Zrange 0 n).filter (fun i=>decide (i∈CanonicalReps n ps)) ⊆ CanonicalReps n ps:=by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2
  have hl: ((SumLib.Zrange 0 n).filter (fun i=>decide (i∈CanonicalReps n ps))).length≤(CanonicalReps n ps).length:=(hnodup.subperm hsub).length_le
  have hr:(CanonicalReps n ps).length=ps.length:=by simp only[CanonicalReps,List.length_map]
  change Int.ofNat _≤Int.ofNat ps.length
  exact Int.ofNat_le.mpr (by omega)

theorem short_mode (q:List Int) (c l r j:Int) (hb:0≤l ∧ l<r ∧ r≤Zlength q ∧ r-l≤2)
    (hj:l≤j ∧ j<r) (hc:Znth j q 0=c):Mode c q l r:=by
  have hl:=slice_length q l r (by omega) hb.2.2.1
  have hm:=SumLib.Znth_In_Zlength (sublist l r q) 0 (j-l) (by omega)
  rw[Znth_sublist 0 l (j-l) r q (by omega) (by omega),Int.sub_add_cancel,hc] at hm
  have hp:0<(sublist l r q).count c:=List.count_pos_iff.mpr hm
  refine ⟨hb.1,hb.2.1,hb.2.2.1,?_⟩
  change (r-l+1)/2≤((sublist l r q).count c:Int)
  omega

theorem canonical_good (p ps:List Int) (hn:1≤Zlength p) (hbits:Forall (fun c=>c=48 ∨ c=49) p)
    (hs:ThreeSeparated ps) (hp:∀a,a∈ps → (0≤a ∧ a<Zlength p) ∧ Znth a p 0=49)
    (hcov:∀i,0≤i ∧ i<Zlength p → Znth i p 0=49 → CoveredBy ps i):PGood p (CanonicalOutput (Zlength p) ps):=by
  let n:=Zlength p
  let q:=CanonicalOutput n ps
  have hlen:Zlength q=n:=canonical_length n ps (by omega)
  refine ⟨hlen,canonical_binary n ps,?_⟩
  intro i hi
  have hbit:Znth i p 0=48 ∨ Znth i p 0=49:=hbits.mem (SumLib.Znth_In_Zlength p 0 i hi)
  rcases hbit with hzero|hone
  · by_cases hrep:i∈CanonicalReps n ps
    · obtain ⟨a,hamem,he⟩:=List.mem_map.mp hrep
      obtain ⟨ha,haval⟩:=hp a hamem
      have hne:i≠a:=by
        intro hh
        have hhval:Znth i p 0=49:=by rw[hh];exact haval
        omega
      have hai:a<n-1 ∧ i=a+1:=by
        unfold CanonicalRep at he
        by_cases hh:a+1≤n-1
        · rw[min_eq_left hh] at he;omega
        · rw[min_eq_right (by omega)] at he;omega
      have hqzero:Znth a q 0=48:=by
        rw[canonical_read n a ps ha,if_neg (selected_not_rep n ps hs a hamem hai.1)]
      refine ⟨a,i+1,by omega,by omega,?_⟩
      rw[hzero]
      exact short_mode q 48 a (i+1) a (by omega) (by omega) hqzero
    · have hqzero:Znth i q 0=48:=by rw[canonical_read n i ps hi,if_neg hrep]
      refine ⟨i,i+1,by omega,by omega,?_⟩
      rw[hzero]
      exact short_mode q 48 i (i+1) i (by omega) (by omega) hqzero
  · obtain ⟨a,hamem,hcover⟩:=hcov i hi hone
    obtain ⟨ha,haval⟩:=hp a hamem
    let j:=CanonicalRep n a
    have hj:0≤j ∧ j<n:=rep_bounds n a ha
    have hnear:i-1≤j ∧ j≤i+1:=by
      unfold j CanonicalRep
      by_cases hh:a+1≤n-1
      · rw[min_eq_left hh];omega
      · rw[min_eq_right (by omega)];omega
    have hrep:j∈CanonicalReps n ps:=List.mem_map.mpr ⟨a,hamem,rfl⟩
    have hqone:Znth j q 0=49:=by rw[canonical_read n j ps hj,if_pos hrep]
    by_cases hij:i≤j
    · refine ⟨i,j+1,by omega,by omega,?_⟩
      rw[hone]
      exact short_mode q 49 i (j+1) j (by omega) (by omega) hqone
    · refine ⟨j,i+1,by omega,by omega,?_⟩
      rw[hone]
      exact short_mode q 49 j (i+1) j (by omega) (by omega) hqone

theorem cover_optimal (p ps:List Int) (hn:1≤Zlength p) (hbits:Forall (fun c=>c=48 ∨ c=49) p)
    (hs:ThreeSeparated ps) (hp:∀a,a∈ps → (0≤a ∧ a<Zlength p) ∧ Znth a p 0=49)
    (hcov:∀i,0≤i ∧ i<Zlength p → Znth i p 0=49 → CoveredBy ps i):FValue p (Zlength ps):=by
  have hgood:=canonical_good p ps hn hbits hs hp hcov
  have hlo:=pgood_lower p _ ps hgood hs hp
  have hhi:=canonical_count_bound (Zlength p) ps
  have he:Count 49 (CanonicalOutput (Zlength p) ps)=Zlength ps:=by omega
  refine ⟨Zlength ps,⟨⟨CanonicalOutput (Zlength p) ps,hgood,he.symm⟩,?_⟩,rfl⟩
  rintro w ⟨q,hq,rfl⟩
  exact pgood_lower p q ps hq hs hp

theorem map_length {A B:Type} (f:A → B) (xs:List A):Zlength (xs.map f)=Zlength xs:=by
  change Int.ofNat (xs.map f).length=Int.ofNat xs.length
  rw[List.length_map]

theorem slice_binary (s:List Int) (left upto:Int) (hb:Forall (fun c=>c=48 ∨ c=49) s):
    Forall (fun c=>c=48 ∨ c=49) (sublist left upto s):=by
  apply Forall.iff_forall_mem.mpr
  intro x hx
  exact hb.mem (List.mem_of_mem_take (List.mem_of_mem_drop hx))

theorem prefix_value (s ps:List Int) (left upto:Int) (hl:0≤left ∧ left<upto) (hu:upto≤Zlength s)
    (hb:Forall (fun c=>c=48 ∨ c=49) s) (hs:ThreeSeparated ps)
    (hp:∀a,a∈ps → (left≤a ∧ a<upto) ∧ Znth a s 0=49)
    (hc:∀i,left≤i ∧ i<upto → Znth i s 0=49 → CoveredBy ps i):FValue (sublist left upto s) (Zlength ps):=by
  have hlen:=slice_length s left upto (by omega) hu
  have hvalid:∀a,a∈ps.map (fun x=>x-left) → (0≤a ∧ a<Zlength (sublist left upto s)) ∧ Znth a (sublist left upto s) 0=49:=by
    intro a ha
    obtain ⟨x,hx,rfl⟩:=List.mem_map.mp ha
    obtain ⟨hx,hbit⟩:=hp x hx
    refine ⟨by omega,?_⟩
    rw[Znth_sublist 0 left (x-left) upto s hl.1 (by omega),Int.sub_add_cancel]
    exact hbit
  have hsep:ThreeSeparated (ps.map (fun x=>x-left)):=by
    apply List.pairwise_map.mpr
    exact hs.imp (by intro x y hxy;omega)
  have hcover:∀i,0≤i ∧ i<Zlength (sublist left upto s) → Znth i (sublist left upto s) 0=49 → CoveredBy (ps.map (fun x=>x-left)) i:=by
    intro i hi hbit
    rw[Znth_sublist 0 left i upto s hl.1 (by omega)] at hbit
    obtain ⟨a,ha,hac⟩:=hc (i+left) (by omega) hbit
    exact ⟨a-left,List.mem_map.mpr ⟨a,ha,rfl⟩,by omega,by omega⟩
  have hh:=cover_optimal (sublist left upto s) (ps.map (fun x=>x-left)) (by omega) (slice_binary s left upto hb) hsep hvalid hcover
  rw[map_length] at hh
  exact hh

theorem summary_from_cover (s ps:List Int) (left upto cover count:Int)
    (hl:0≤left ∧ left≤upto) (hu:upto≤Zlength s) (hb:Forall (fun c=>c=48 ∨ c=49) s)
    (hlen:Zlength ps=count) (hv:Forall (fun p=>(left≤p ∧ p<upto) ∧ Znth p s 0=49) ps)
    (hs:ThreeSeparated ps) (hc:∀i,left≤i ∧ i<upto → Znth i s 0=49 → CoveredBy ps i)
    (hf:(ps=[] ∧ cover=left-1) ∨ ∃pre last,ps=pre++[last] ∧ cover=last+2):PrefixCoverSummary s left upto cover count:=by
  refine ⟨⟨hl.2,hu⟩,ps,hlen,hv,hs,hc,hf,?_⟩
  intro hpos
  rw[←hlen]
  exact prefix_value s ps left upto (by omega) hu hb hs (by intro x hx;exact hv.mem hx) hc

theorem summary_empty (s:List Int) (left:Int) (hl:0≤left ∧ left≤Zlength s):PrefixCoverSummary s left left (left-1) 0:=by
  refine ⟨⟨by omega,hl.2⟩,[],rfl,Forall.nil,List.Pairwise.nil,?_,Or.inl ⟨rfl,rfl⟩,?_⟩
  · intro i hi hbit;omega
  · intro hpos;omega

theorem separated_last (ps pre:List Int) (last:Int) (hs:ThreeSeparated ps) (he:ps=pre++[last])
    (x:Int) (hx:x∈ps):x=last ∨ x+3≤last:=by
  rw[he] at hs hx
  obtain ⟨hpre,hlast,hcross⟩:=List.pairwise_append.mp hs
  rcases List.mem_append.mp hx with hx|hx
  · exact Or.inr (hcross x hx last List.mem_cons_self)
  · exact Or.inl (List.mem_singleton.mp hx)

theorem summary_new_one (s:List Int) (left upto cover count:Int)
    (hl:0≤left) (hb:Forall (fun c=>c=48 ∨ c=49) s) (hsummary:PrefixCoverSummary s left upto cover count)
    (hu:upto<Zlength s) (hbit:Znth upto s 0=49) (huncovered:cover<upto):
    PrefixCoverSummary s left (upto+1) (upto+2) (count+1):=by
  obtain ⟨hr,ps,hlen,hvalid,hsep,hcover,hfront,hvalue⟩:=hsummary
  have hbefore:∀x,x∈ps → x+3≤upto:=by
    intro x hx
    rcases hfront with ⟨rfl,hcover⟩|⟨pre,last,he,hcover⟩
    · exact False.elim (List.not_mem_nil hx)
    · have hh:=separated_last ps pre last hsep he x hx
      omega
  apply summary_from_cover s (ps++[upto]) left (upto+1) (upto+2) (count+1) (by omega) (by omega) hb
  · rw[Zlength_app,hlen];rfl
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · have hh:=hvalid.mem hx;exact ⟨by omega,hh.2⟩
    · have he:=List.mem_singleton.mp hx;subst x;exact ⟨by omega,hbit⟩
  · apply List.pairwise_append.mpr
    refine ⟨hsep,by simp only[List.pairwise_singleton],?_⟩
    intro x hx y hy
    have he:=List.mem_singleton.mp hy
    rw[he]
    exact hbefore x hx
  · intro i hi hbit
    by_cases hold:i<upto
    · obtain ⟨a,ha,hc⟩:=hcover i (by omega) hbit
      exact ⟨a,List.mem_append.mpr (Or.inl ha),hc⟩
    · have he:i=upto:=by omega
      exact ⟨upto,List.mem_append.mpr (Or.inr List.mem_cons_self),by omega,by omega⟩
  · exact Or.inr ⟨ps,upto,rfl,rfl⟩

theorem summary_no_new (s:List Int) (left upto cover count:Int)
    (hl:0≤left) (hb:Forall (fun c=>c=48 ∨ c=49) s) (hsummary:PrefixCoverSummary s left upto cover count)
    (hu:upto<Zlength s) (hno:Znth upto s 0≠49 ∨ upto≤cover):PrefixCoverSummary s left (upto+1) cover count:=by
  obtain ⟨hr,ps,hlen,hvalid,hsep,hcover,hfront,hvalue⟩:=hsummary
  apply summary_from_cover s ps left (upto+1) cover count (by omega) (by omega) hb hlen _ hsep _ hfront
  · apply Forall.iff_forall_mem.mpr
    intro x hx
    have hh:=hvalid.mem hx
    exact ⟨by omega,hh.2⟩
  · intro i hi hbit
    by_cases hold:i<upto
    · exact hcover i (by omega) hbit
    · have he:i=upto:=by omega
      rw[he] at hbit ⊢
      have hcovered:upto≤cover:=by rcases hno with hn|hn;exact False.elim (hn hbit);exact hn
      rcases hfront with ⟨he,hc⟩|⟨pre,last,he,hc⟩
      · omega
      · have hlast:last∈ps:=by rw[he];exact List.mem_append.mpr (Or.inr List.mem_cons_self)
        have hh:=hvalid.mem hlast
        exact ⟨last,hlast,by omega,by omega⟩

theorem summary_value (s:List Int) (left upto cover count:Int) (hsummary:PrefixCoverSummary s left upto cover count)
    (hpos:left<upto):FValue (sublist left upto s) count:=by
  obtain ⟨hr,ps,hlen,hvalid,hsep,hcover,hfront,hvalue⟩:=hsummary
  exact hvalue hpos

theorem sumRange_empty (lo hi:Int) (f:Int → Int) (h:hi<lo):sumRange lo hi f=0:=by
  exact SumLib.sum_Z_range_empty lo (hi+1) f (by omega)

theorem sumRange_ext (lo hi:Int) (f g:Int → Int) (h:∀i,lo≤i ∧ i≤hi → f i=g i):sumRange lo hi f=sumRange lo hi g:=by
  apply SumLib.sum_Z_range_ext
  intro i hi
  exact h i (by omega)

theorem sumRange_snoc (lo hi:Int) (f:Int → Int) (h:lo≤hi):sumRange lo hi f=sumRange lo (hi-1) f+f hi:=by
  unfold sumRange
  rw[show hi-1+1=hi by omega]
  exact SumLib.sum_Z_range_extend_right lo hi f h

theorem rows_empty (s:List Int):CompletedRows s 0 0:=by
  refine ⟨fun _ _=>0,?_,?_⟩
  · intro i j hi hj;omega
  · rw[sumRange_empty 0 (0-1) _ (by omega)]

theorem row_empty (s:List Int) (left:Int):CurrentRow s left left 0:=by
  refine ⟨fun _=>0,?_,?_⟩
  · intro right hr;omega
  · rw[sumRange_empty (left+1) left _ (by omega)]

theorem row_extend (s:List Int) (left upto row_total value:Int) (hl:left≤upto)
    (hrow:CurrentRow s left upto row_total) (hv:FValue (sublist left (upto+1) s) value):
    CurrentRow s left (upto+1) (row_total+value):=by
  obtain ⟨f,hf,hsum⟩:=hrow
  let g:=fun right=>if right=upto+1 then value else f right
  refine ⟨g,?_,?_⟩
  · intro right hr
    by_cases he:right=upto+1
    · subst right
      simpa only[g,if_true] using hv
    · change FValue _ (if right=upto+1 then value else f right)
      rw[if_neg he]
      exact hf right (by omega)
  · rw[sumRange_snoc (left+1) (upto+1) g (by omega),show upto+1-1=upto by omega]
    have he:sumRange (left+1) upto g=sumRange (left+1) upto f:=by
      apply sumRange_ext
      intro i hi
      exact if_neg (by omega)
    rw[he,←hsum]
    simp only[g,if_true]

theorem rows_extend (s:List Int) (upto total row_total:Int) (hu:0≤upto)
    (hrows:CompletedRows s upto total) (hrow:CurrentRow s upto (Zlength s) row_total):
    CompletedRows s (upto+1) (total+row_total):=by
  obtain ⟨f,hf,htotal⟩:=hrows
  obtain ⟨row,hrow,hrowtotal⟩:=hrow
  let g:=fun i j=>if i=upto then row j else f i j
  refine ⟨g,?_,?_⟩
  · intro i j hi hj
    by_cases he:i=upto
    · subst i
      simpa only[g,if_true] using hrow j hj
    · change FValue _ (if i=upto then row j else f i j)
      rw[if_neg he]
      exact hf i j (by omega) hj
  · rw[show upto+1-1=upto by omega,sumRange_snoc 0 upto _ hu]
    have he:sumRange 0 (upto-1) (fun i=>sumRange (i+1) (Zlength s) (g i))=
        sumRange 0 (upto-1) (fun i=>sumRange (i+1) (Zlength s) (f i)):=by
      apply sumRange_ext
      intro i hi
      apply sumRange_ext
      intro j hj
      exact if_neg (by omega)
    rw[he,←htotal]
    have hnew:sumRange (upto+1) (Zlength s) (g upto)=row_total:=by
      change sumRange (upto+1) (Zlength s) (fun j=>if upto=upto then row j else f upto j)=row_total
      simp only[if_true]
      exact hrowtotal.symm
    rw[hnew]

theorem rows_complete (s:List Int) (total:Int) (hc:CompletedRows s (Zlength s) total):Spec s total:=by
  obtain ⟨f,hf,hsum⟩:=hc
  refine ⟨f,?_,hsum⟩
  intro i j hi
  exact hf i j (by omega) (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P060_1930D1_sum_over_all_substrings_lib
