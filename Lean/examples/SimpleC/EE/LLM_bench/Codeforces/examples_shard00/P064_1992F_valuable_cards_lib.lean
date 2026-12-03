import SimpleC.SL.LeanPrinterPrelude
import AUXLib.MonotonicList
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Int.Interval
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib
open AUXLib
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

-- A sublist selects occurrences, so repeated card values remain distinct choices.
def ProductReachable (seg:List Int) (p:Int):Prop:=∃chosen:List Int,chosen.Sublist seg ∧ chosen.prod=p

def BadCardSegment (x:Int) (seg:List Int):Prop:=∀chosen:List Int,chosen.Sublist seg → chosen.prod≠x

def BadPartition (x:Int) (a cuts:List Int):Prop:=
  2 ≤ Zlength cuts ∧ Znth 0 cuts 0=0 ∧ Znth (Zlength cuts-1) cuts 0=Zlength a ∧ mono_inc cuts ∧
  ∀i,0 ≤ i ∧ i < Zlength cuts-1 → BadCardSegment x (sublist (Znth i cuts 0) (Znth (i+1) cuts 0) a)

def Pre (x:Int) (a:List Int):Prop:=
  (2 ≤ x ∧ x ≤ 100000) ∧ (1 ≤ Zlength a ∧ Zlength a ≤ 100000) ∧ Forall (fun v=>(1 ≤ v ∧ v ≤ 200000) ∧ v≠x) a

def Spec (x:Int) (a:List Int) (out:Int):Prop:=∃cuts,BadPartition x a cuts ∧ out=Zlength cuts-1 ∧
  ∀other,BadPartition x a other → out ≤ Zlength other-1

def ReachableDivisorProducts (x:Int) (seg products:List Int):Prop:=products.Nodup ∧ ∀p,
  p∈products ↔ (1 ≤ p ∧ p ≤ x) ∧ (∃k,x=p*k) ∧ ProductReachable seg p

noncomputable def ValuableBitmap (x:Int) (products bitmap:List Int):Prop:=∀p,0 ≤ p ∧ p ≤ x →
  Znth p bitmap 0=if p∈products then 1 else 0

def ValuablePrefixCuts (x:Int) (a:List Int) (i segments:Int) (starts:List Int):Prop:=
  Zlength starts=segments ∧ 1 ≤ segments ∧ Znth 0 starts 0=0 ∧ mono_inc starts ∧
  (0 ≤ Znth (Zlength starts-1) starts 0 ∧ Znth (Zlength starts-1) starts 0 ≤ i) ∧
  ((i=0 ∧ starts=[0]) ∨ (0 < i ∧ Znth (Zlength starts-1) starts 0 < i)) ∧
  (∀k,0 ≤ k ∧ k < Zlength starts-1 → BadCardSegment x (sublist (Znth k starts 0) (Znth (k+1) starts 0) a)) ∧
  BadCardSegment x (sublist (Znth (Zlength starts-1) starts 0) i a) ∧
  ∀alternative,BadPartition x (sublist 0 i a) alternative → segments ≤ Zlength alternative-1

def ValuableOuterState (x:Int) (a:List Int) (i segments:Int) (products:List Int):Prop:=∃starts,
  ValuablePrefixCuts x a i segments starts ∧ ReachableDivisorProducts x (sublist (Znth (Zlength starts-1) starts 0) i a) products

def ValuableClosureState (x:Int) (seg:List Int) (v:Int) (base:List Int) (scanned:Int) (products:List Int) (reaches:Int):Prop:=
  ReachableDivisorProducts x seg base ∧ products.Nodup ∧
  (∀p,p∈products ↔ p∈base ∨ ∃q,q∈sublist 0 scanned base ∧ p=q*v ∧ (1 ≤ p ∧ p ≤ x) ∧ ∃k,x=p*k) ∧
  ((reaches=1 ∧ ∃q,q∈sublist 0 scanned base ∧ q*v=x) ∨
   (reaches=0 ∧ ∀q,q∈sublist 0 scanned base → q*v≠x))

noncomputable def ValuableClearingState (x:Int) (products:List Int) (cleared:Int) (bitmap:List Int):Prop:=
  ValuableBitmap x (sublist cleared (Zlength products) products) bitmap

def ValuableForcedHistory (x:Int) (a:List Int) (i segments:Int) (products:List Int):Prop:=∃starts,
  ValuablePrefixCuts x a i segments starts ∧ ReachableDivisorProducts x (sublist (Znth (Zlength starts-1) starts 0) i a) products ∧
  ∀k,0 ≤ k ∧ k < Zlength starts-1 → ¬BadCardSegment x (sublist (Znth k starts 0) (Znth (k+1) starts 0+1) a)

def ValuablePartitionAlignment (x:Int) (a:List Int) (processed segments:Int) (starts:List Int):Prop:=∀endpoint alternative,
  processed ≤ endpoint ∧ endpoint ≤ Zlength a → BadPartition x (sublist 0 endpoint a) alternative →
  segments ≤ Zlength alternative-1 ∧ ∀k,0 ≤ k ∧ k < segments → Znth k alternative 0 ≤ Znth k starts 0

def ValuableAlignedHistory (x:Int) (a:List Int) (i segments:Int) (products:List Int):Prop:=∃starts,
  ValuablePrefixCuts x a i segments starts ∧ ReachableDivisorProducts x (sublist (Znth (Zlength starts-1) starts 0) i a) products ∧
  (∀k,0 ≤ k ∧ k < Zlength starts-1 → ¬BadCardSegment x (sublist (Znth k starts 0) (Znth (k+1) starts 0+1) a)) ∧
  ValuablePartitionAlignment x a i segments starts

theorem reachable_empty (p:Int):ProductReachable [] p ↔ p=1 := by
  constructor
  · rintro ⟨xs,hs,hp⟩
    have he:xs=[]:=List.sublist_nil.mp hs
    subst xs
    exact hp.symm
  · intro hp;exact ⟨[],List.Sublist.refl [],hp.symm⟩

theorem reachable_one (seg:List Int):ProductReachable seg 1:=⟨[],List.nil_sublist seg,rfl⟩

theorem reachable_snoc (seg:List Int) (v p:Int):ProductReachable (seg++[v]) p ↔
    ProductReachable seg p ∨ ∃q,ProductReachable seg q ∧ p=q*v := by
  constructor
  · rintro ⟨xs,hxs,hp⟩
    obtain ⟨pre,post,he,hpre,hpost⟩:=List.sublist_append_iff.mp hxs
    rcases List.sublist_singleton.mp hpost with hpost|hpost
    · subst post
      rw[List.append_nil] at he
      subst xs
      exact Or.inl ⟨pre,hpre,hp⟩
    · subst post
      subst xs
      rw[List.prod_append,List.prod_singleton] at hp
      exact Or.inr ⟨pre.prod,⟨pre,hpre,rfl⟩,hp.symm⟩
  · rintro (⟨xs,hxs,hp⟩|⟨q,⟨xs,hxs,hq⟩,hp⟩)
    · exact ⟨xs,hxs.trans (List.sublist_append_left seg [v]),hp⟩
    · refine ⟨xs++[v],hxs.append (List.Sublist.refl [v]),?_⟩
      rw[List.prod_append,List.prod_singleton,hq,←hp]

theorem reachable_mono (xs ys:List Int) (p:Int) (hs:xs.Sublist ys) (hp:ProductReachable xs p):ProductReachable ys p := by
  obtain ⟨chosen,hc,he⟩:=hp
  exact ⟨chosen,hc.trans hs,he⟩

theorem bad_iff_not_reachable (x:Int) (seg:List Int):BadCardSegment x seg ↔ ¬ProductReachable seg x := by
  constructor
  · intro h ⟨chosen,hc,he⟩;exact h chosen hc he
  · intro h chosen hc he;exact h ⟨chosen,hc,he⟩

theorem bad_mono (x:Int) (xs ys:List Int) (hs:xs.Sublist ys) (hb:BadCardSegment x ys):BadCardSegment x xs:=
  fun chosen hc=>hb chosen (hc.trans hs)

theorem bad_empty (x:Int) (hx:2 ≤ x):BadCardSegment x [] := by
  rw[bad_iff_not_reachable,reachable_empty];omega

theorem reachable_positive (seg:List Int) (p:Int) (hv:Forall (fun v=>1 ≤ v) seg) (hp:ProductReachable seg p):1 ≤ p := by
  obtain ⟨chosen,hc,rfl⟩:=hp
  have hh:∀v∈chosen,1 ≤ v:=fun v hmem=>hv.mem (hc.subset hmem)
  induction chosen with
  | nil=>exact le_refl _
  | cons v vs ih=>
    have hv:=hh v List.mem_cons_self
    have hs:=ih ((List.sublist_cons_self v vs).trans hc) (fun z hz=>hh z (List.mem_cons_of_mem v hz))
    rw[List.prod_cons]
    nlinarith

theorem bad_singleton (x v:Int) (hx:2 ≤ x) (hv:v≠x):BadCardSegment x [v] := by
  intro chosen hc
  rcases List.sublist_singleton.mp hc with he|he
  · subst chosen;change (1:Int)≠x;omega
  · subst chosen;simpa only[List.prod_singleton] using hv

theorem aligned_to_outer (x:Int) (a:List Int) (i segments:Int) (products:List Int)
    (h:ValuableAlignedHistory x a i segments products):ValuableOuterState x a i segments products := by
  obtain ⟨starts,hc,hr,hf,ha⟩:=h
  exact ⟨starts,hc,hr⟩

theorem aligned_to_forced (x:Int) (a:List Int) (i segments:Int) (products:List Int)
    (h:ValuableAlignedHistory x a i segments products):ValuableForcedHistory x a i segments products := by
  obtain ⟨starts,hc,hr,hf,ha⟩:=h
  exact ⟨starts,hc,hr,hf⟩

theorem alignment_initial (x:Int) (a:List Int):ValuablePartitionAlignment x a 0 1 [0] := by
  intro endpoint alternative he hp
  refine ⟨by have h:=hp.1;omega,?_⟩
  intro k hk
  have hk0:k=0:=by omega
  subst k
  rw[hp.2.1];exact le_refl _

theorem alignment_no_cut (x:Int) (a:List Int) (i segments:Int) (starts:List Int)
    (h:ValuablePartitionAlignment x a i segments starts):ValuablePartitionAlignment x a (i+1) segments starts := by
  intro endpoint alternative he hp
  exact h endpoint alternative (by omega) hp

theorem slice_length (a:List Int) (lo hi:Int) (h:0 ≤ lo ∧ lo ≤ hi ∧ hi ≤ Zlength a):
    Zlength (sublist lo hi a)=hi-lo := by
  exact ListLib.Zlength_sublist lo hi a ⟨h.1,h.2.1⟩ h.2.2

theorem slice_snoc (a:List Int) (lo i:Int) (h:0 ≤ lo ∧ lo ≤ i ∧ i < Zlength a):
    sublist lo (i+1) a=sublist lo i a++[Znth i a 0] := by
  rw[sublist_split lo (i+1) i a ⟨h.1,h.2.1⟩ (by omega),sublist_single 0 i a (by omega)]

theorem slice_sublist (a:List Int) (lo hi:Int):(sublist lo hi a).Sublist a :=
  (List.drop_sublist lo.toNat (a.take hi.toNat)).trans (List.take_sublist hi.toNat a)

theorem slice_inside (a:List Int) (l h lo hi:Int) (hb:0 ≤ l ∧ l ≤ lo ∧ lo ≤ hi ∧ hi ≤ h):
    (sublist lo hi a).Sublist (sublist l h a) := by
  have he:sublist (lo-l) (hi-l) (sublist l h a)=sublist lo hi a:=by
    have hh:=ListLib.Zsublist_Zsublist (hi-l) h (lo-l) l a hb.1 (by omega) (by omega)
    simpa only[Int.sub_add_cancel] using hh
  rw[←he];exact slice_sublist _ _ _

theorem length_snoc (a:List Int) (v:Int):Zlength (a++[v])=Zlength a+1:=by
  simp only[Zlength,List.length_append,List.length_singleton]
  change ((a.length+1:Nat):Int)=(a.length:Int)+1
  omega

theorem read_append_left (a b:List Int) (i:Int) (h:0 ≤ i ∧ i < Zlength a):
    Znth i (a++b) 0=Znth i a 0:=ListLib.app_Znth1 0 a b i h

theorem read_last (a:List Int) (v:Int):Znth (Zlength a) (a++[v]) 0=v := by
  have h:Znth (Zlength a) (a++[v]) 0=Znth (Zlength a-Zlength a) [v] 0:=
    ListLib.app_Znth2 0 a [v] (Zlength a) (le_refl _)
  simpa only[Int.sub_self] using h

theorem read_mem (a:List Int) (i:Int) (h:0 ≤ i ∧ i < Zlength a):Znth i a 0∈a := by
  exact (Forall_Znth (fun z=>z∈a) 0 a).mp (Forall.iff_forall_mem.mpr (fun _ h=>h)) i h

theorem mono_bounds (cuts:List Int) (hfirst:Znth 0 cuts 0=0) (hm:mono_inc cuts)
    (i:Int) (hi:0 ≤ i ∧ i < Zlength cuts):0 ≤ Znth i cuts 0 ∧ Znth i cuts 0 ≤ Znth (Zlength cuts-1) cuts 0 := by
  constructor
  · by_cases he:i=0
    · rw[he,hfirst]
    · have hh:=hm 0 i (le_refl _) (by omega) hi.2;rw[hfirst] at hh;omega
  · by_cases he:i=Zlength cuts-1
    · rw[he]
    · have hh:=hm i (Zlength cuts-1) hi.1 (by omega) (by omega);omega

theorem mono_snoc (cuts:List Int) (i:Int) (hl:1 ≤ Zlength cuts) (hm:mono_inc cuts)
    (hi:Znth (Zlength cuts-1) cuts 0 < i):mono_inc (cuts++[i]) := by
  intro p q hp hpq hq
  rw[length_snoc] at hq
  have hp':0 ≤ p ∧ p < Zlength cuts:=by omega
  rw[read_append_left cuts [i] p hp']
  by_cases hq':q < Zlength cuts
  · rw[read_append_left cuts [i] q (by omega)];exact hm p q hp hpq hq'
  · have he:q=Zlength cuts:=by omega
    rw[he,read_last]
    by_cases he':p=Zlength cuts-1
    · simpa only[he'] using hi
    · have hh:=hm p (Zlength cuts-1) hp (by omega) (by omega);omega

theorem reachable_singleton (v p:Int):ProductReachable [v] p ↔ p=1 ∨ p=v := by
  change ProductReachable ([]++[v]) p ↔ _
  rw[reachable_snoc,reachable_empty]
  constructor
  · rintro (h|⟨q,hq,hp⟩)
    · exact Or.inl h
    · have he:=(reachable_empty q).mp hq;subst q;exact Or.inr (by simpa only[Int.one_mul] using hp)
  · rintro (h|h)
    · exact Or.inl h
    · exact Or.inr ⟨1,reachable_one [],by simpa only[Int.one_mul] using h⟩

theorem table_empty (x:Int) (hx:2 ≤ x):ReachableDivisorProducts x [] [1] := by
  refine ⟨List.nodup_singleton _,?_⟩
  intro p
  simp only[List.mem_singleton,reachable_empty]
  constructor
  · intro h;subst p;exact ⟨by omega,⟨x,by omega⟩,rfl⟩
  · intro h;exact h.2.2

theorem table_singleton (x v:Int) (hx:2 ≤ x) (hv:1 ≤ v ∧ v ≤ x) (hd:∃k,x=v*k):
    (v≠1 → ReachableDivisorProducts x [v] [1,v]) ∧
    (v=1 → ReachableDivisorProducts x [v] [1]) := by
  constructor
  · intro hn
    refine ⟨by simp only[List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_false_eq_true,List.nodup_nil,and_true];exact Ne.symm hn,?_⟩
    intro p
    simp only[List.mem_cons,List.not_mem_nil,or_false,reachable_singleton]
    constructor
    · rintro (rfl|rfl)
      · exact ⟨by omega,⟨x,by omega⟩,Or.inl rfl⟩
      · exact ⟨hv,hd,Or.inr rfl⟩
    · intro h;exact h.2.2
  · intro he;subst v
    refine ⟨List.nodup_singleton _,?_⟩
    intro p
    simp only[List.mem_singleton,reachable_singleton,or_self]
    constructor
    · rintro rfl;exact ⟨by omega,⟨x,by omega⟩,rfl⟩
    · exact fun h=>h.2.2

theorem closure_initial (x:Int) (seg:List Int) (v:Int) (base:List Int)
    (h:ReachableDivisorProducts x seg base):ValuableClosureState x seg v base 0 base 0 := by
  refine ⟨h,h.1,?_,Or.inr ⟨rfl,?_⟩⟩
  · intro p;change p∈base ↔ p∈base ∨ ∃q,q∈([]:List Int) ∧ _
    simp only[List.not_mem_nil,false_and,exists_false,or_false]
  · intro q hq;exact False.elim (List.not_mem_nil hq)

theorem closure_products_bounds (x:Int) (seg:List Int) (v:Int) (base:List Int) (j:Int) (products:List Int) (reaches:Int)
    (h:ValuableClosureState x seg v base j products reaches):∀p∈products,1 ≤ p ∧ p ≤ x := by
  intro p hp
  rcases (h.2.2.1 p).mp hp with hp|⟨q,hq,he,hb,hd⟩
  · exact ((h.1.2 p).mp hp).1
  · exact hb

theorem table_absent_bad (x:Int) (seg products:List Int) (hx:1 ≤ x)
    (h:ReachableDivisorProducts x seg products) (hn:x∉products):BadCardSegment x seg := by
  rw[bad_iff_not_reachable];intro hp
  exact hn ((h.2 x).mpr ⟨by omega,⟨1,by omega⟩,hp⟩)

theorem bitmap_zero (x:Int) (products bitmap:List Int) (p:Int) (h:ValuableBitmap x products bitmap)
    (hp:0 ≤ p ∧ p ≤ x) (hz:Znth p bitmap 0=0):p∉products := by
  intro hmem;have hh:=h p hp;rw[if_pos hmem,hz] at hh;omega

theorem bitmap_nonzero (x:Int) (products bitmap:List Int) (p:Int) (h:ValuableBitmap x products bitmap)
    (hp:0 ≤ p ∧ p ≤ x) (hz:Znth p bitmap 0≠0):p∈products := by
  by_contra hn;have hh:=h p hp;rw[if_neg hn] at hh;exact hz hh

theorem bitmap_append (x:Int) (products bitmap:List Int) (p:Int) (h:ValuableBitmap x products bitmap)
    (hp:0 ≤ p ∧ p ≤ x) (hl:Zlength bitmap=x+1):ValuableBitmap x (products++[p]) (replace_Znth p 1 bitmap) := by
  intro q hq
  by_cases he:q=p
  · subst q
    rw[Znth_replace_Znth_Same 0 bitmap p 1 (by omega),if_pos (by simp only[List.mem_append,List.mem_singleton,or_true])]
  · rw[Znth_replace_Znth_Diff 0 bitmap p q 1 (by omega) (by omega) (Ne.symm he),h q hq]
    simp only[List.mem_append,List.mem_singleton,he,or_false]

theorem closure_complete (x:Int) (actual shadow:List Int) (v:Int) (base products:List Int) (reaches:Int)
    (hx:2 ≤ x) (hv:1 ≤ v) (hc:ValuableClosureState x shadow v base (Zlength base) products reaches)
    (hr:ReachableDivisorProducts x actual base) (hb:BadCardSegment x actual):
    ReachableDivisorProducts x (actual++[v]) products ∧
    (reaches=0 → BadCardSegment x (actual++[v])) ∧ (reaches=1 → ¬BadCardSegment x (actual++[v])) := by
  obtain ⟨_,hnd,hm,hflag⟩:=hc
  rw[sublist_self base (Zlength base) rfl] at hm hflag
  have hn:ReachableDivisorProducts x (actual++[v]) products:=by
    refine ⟨hnd,?_⟩
    intro p;rw[hm p,reachable_snoc]
    constructor
    · rintro (hp|⟨q,hq,he,hbounds,hdiv⟩)
      · have hh:=(hr.2 p).mp hp;exact ⟨hh.1,hh.2.1,Or.inl hh.2.2⟩
      · have hh:=(hr.2 q).mp hq;exact ⟨hbounds,hdiv,Or.inr ⟨q,hh.2.2,he⟩⟩
    · rintro ⟨hpb,hpd,hpr⟩
      rcases hpr with hp|⟨q,hq,he⟩
      · exact Or.inl ((hr.2 p).mpr ⟨hpb,hpd,hp⟩)
      · right;refine ⟨q,(hr.2 q).mpr ⟨?_,?_,hq⟩,he,hpb,hpd⟩
        · constructor
          · by_contra hh
            have hq0:q ≤ 0:=by omega
            nlinarith [mul_nonpos_of_nonpos_of_nonneg hq0 (by omega : 0 ≤ v)]
          · have hqpos:0 < q:=by
              by_contra hh
              have hq0:q ≤ 0:=by omega
              nlinarith [mul_nonpos_of_nonpos_of_nonneg hq0 (by omega : 0 ≤ v)]
            nlinarith
        · obtain ⟨k,hk⟩:=hpd;exact ⟨v*k,by rw[hk,he];ring⟩
  refine ⟨hn,?_,?_⟩
  · intro hz;rw[bad_iff_not_reachable];intro hp
    have hmem:=(hn.2 x).mpr ⟨by omega,⟨1,by omega⟩,hp⟩
    rcases (hm x).mp hmem with hold|⟨q,hq,hqx,_,_⟩
    · exact (bad_iff_not_reachable x actual).mp hb ((hr.2 x).mp hold).2.2
    · rcases hflag with ⟨ho,_⟩|⟨_,hno⟩
      · omega
      · exact hno q hq hqx.symm
  · intro ho hbad
    rcases hflag with ⟨_,q,hq,hqx⟩|⟨hz,_⟩
    · have hmem:=(hm x).mpr (Or.inr ⟨q,hq,hqx.symm,by omega,⟨1,by omega⟩⟩)
      exact (bad_iff_not_reachable x (actual++[v])).mp hbad ((hn.2 x).mp hmem).2.2
    · omega

theorem table_nondivisible (x:Int) (seg products:List Int) (v:Int)
    (hr:ReachableDivisorProducts x seg products) (hn:Z.rem x v≠0):
    ReachableDivisorProducts x (seg++[v]) products := by
  refine ⟨hr.1,?_⟩
  intro p;rw[reachable_snoc]
  constructor
  · intro hp;have hh:=(hr.2 p).mp hp;exact ⟨hh.1,hh.2.1,Or.inl hh.2.2⟩
  · rintro ⟨hpb,hpd,hpr⟩
    rcases hpr with hp|⟨q,hq,he⟩
    · exact (hr.2 p).mpr ⟨hpb,hpd,hp⟩
    · obtain ⟨k,hk⟩:=hpd
      apply False.elim;apply hn
      change Int.tmod x v=0
      have hd:v∣x:=⟨q*k,by rw[hk,he];ring⟩
      exact Int.tmod_eq_zero_of_dvd hd



theorem aligned_initial (x:Int) (a:List Int) (hx:2 ≤ x):ValuableAlignedHistory x a 0 1 [1] := by
  have he:sublist 0 0 a=[]:=rfl
  refine ⟨[0],?_,?_,?_,alignment_initial x a⟩
  · refine ⟨rfl,le_refl _,rfl,?_,by decide,Or.inl ⟨rfl,rfl⟩,?_,?_,?_⟩
    · intro i j hi hij hj;change j < (1:Int) at hj;omega
    · intro k hk;change 0 ≤ k ∧ k < (1:Int)-1 at hk;omega
    · change BadCardSegment x (sublist 0 0 a);rw[he];exact bad_empty x hx
    · intro alt hp;have hh:=hp.1;omega
  · change ReachableDivisorProducts x (sublist 0 0 a) [1];rw[he];exact table_empty x hx
  · intro k hk;change 0 ≤ k ∧ k < (1:Int)-1 at hk;omega

theorem aligned_no_cut (x:Int) (a:List Int) (i segments:Int) (old new:List Int)
    (hi:0 ≤ i ∧ i < Zlength a) (h:ValuableAlignedHistory x a i segments old)
    (step:∀starts,ValuablePrefixCuts x a i segments starts →
      ReachableDivisorProducts x (sublist (Znth (Zlength starts-1) starts 0) i a) old →
      ReachableDivisorProducts x (sublist (Znth (Zlength starts-1) starts 0) (i+1) a) new ∧
      BadCardSegment x (sublist (Znth (Zlength starts-1) starts 0) (i+1) a)):
    ValuableAlignedHistory x a (i+1) segments new := by
  obtain ⟨starts,hc,hr,hf,ha⟩:=h
  obtain ⟨hr',hb'⟩:=step starts hc hr
  obtain ⟨hl,hs,hfirst,hm,hlast,hend,hcompleted,hbad,hlower⟩:=hc
  refine ⟨starts,⟨hl,hs,hfirst,hm,by omega,Or.inr (by omega),hcompleted,hb',?_⟩,hr',hf,alignment_no_cut x a i segments starts ha⟩
  intro alt hp;exact (ha (i+1) alt (by omega) hp).1

theorem aligned_cut (x:Int) (a:List Int) (i segments:Int) (old new:List Int)
    (hi:0 ≤ i ∧ i < Zlength a) (h:ValuableAlignedHistory x a i segments old)
    (trigger:∀starts,ValuablePrefixCuts x a i segments starts →
      ReachableDivisorProducts x (sublist (Znth (Zlength starts-1) starts 0) i a) old →
      ProductReachable (sublist (Znth (Zlength starts-1) starts 0) (i+1) a) x)
    (hrnew:ReachableDivisorProducts x (sublist i (i+1) a) new)
    (hbnew:BadCardSegment x (sublist i (i+1) a)):
    ValuableAlignedHistory x a (i+1) (segments+1) new := by
  obtain ⟨starts,hc,hr,hf,ha⟩:=h
  have ht:=trigger starts hc hr
  obtain ⟨hl,hs,hfirst,hm,hlast,hend,hcompleted,hbad,hlower⟩:=hc
  have hipos:0 < i:=by
    by_contra hn
    have he:i=0:=by omega
    have he':Znth (Zlength starts-1) starts 0=i:=by omega
    rw[he'] at ht
    exact (bad_iff_not_reachable x _).mp hbnew ht
  have hlastlt:Znth (Zlength starts-1) starts 0 < i:=by rcases hend with ⟨he,_⟩|⟨_,hh⟩ <;> omega
  have hnewalign:ValuablePartitionAlignment x a (i+1) (segments+1) (starts++[i]):=by
    intro endpoint alt hep hp
    obtain ⟨hcount,hbounds⟩:=ha endpoint alt (by omega) hp
    obtain ⟨hal,ha0,halast,ham,hbadalt⟩:=hp
    have hplen:Zlength (sublist 0 endpoint a)=endpoint:=by
      simpa only[Int.sub_zero] using slice_length a 0 endpoint (by omega)
    rw[hplen] at halast
    have hprev:Znth (segments-1) alt 0 ≤ Znth (Zlength starts-1) starts 0:=by
      simpa only[hl] using hbounds (segments-1) (by omega)
    have hprevbounds:=mono_bounds alt ha0 ham (segments-1) (by omega)
    have hnextbounds:=mono_bounds alt ha0 ham segments (by omega)
    rw[halast] at hprevbounds hnextbounds
    have hboundary:Znth segments alt 0 ≤ i:=by
      by_contra hn
      have hb:=hbadalt (segments-1) (by omega)
      rw[show segments-1+1=segments by omega] at hb
      have hslices:sublist (Znth (segments-1) alt 0) (Znth segments alt 0) (sublist 0 endpoint a)=
          sublist (Znth (segments-1) alt 0) (Znth segments alt 0) a:=by
        apply ListLib.Zsublist_Zsublist0
        · exact hprevbounds.1
        · constructor
          · have hh:=ham (segments-1) segments (by omega) (by omega) (by omega);omega
          · exact hnextbounds.2
      rw[hslices] at hb
      exact (bad_iff_not_reachable x _).mp hb
        (reachable_mono _ _ x (slice_inside a (Znth (segments-1) alt 0) (Znth segments alt 0)
          (Znth (Zlength starts-1) starts 0) (i+1) (by omega)) ht)
    have hcount':segments+1 ≤ Zlength alt-1:=by
      by_contra hn
      have he:segments=Zlength alt-1:=by omega
      rw[he,halast] at hboundary;omega
    refine ⟨hcount',?_⟩
    intro k hk
    by_cases hks:k < segments
    · rw[read_append_left starts [i] k (by omega)];exact hbounds k ⟨hk.1,hks⟩
    · have he:k=Zlength starts:=by omega
      rw[he,read_last];simpa only[hl] using hboundary
  have hnewlen:=length_snoc starts i
  have hnewlast:Znth (Zlength (starts++[i])-1) (starts++[i]) 0=i:=by
    rw[hnewlen,show Zlength starts+1-1=Zlength starts by omega,read_last]
  refine ⟨starts++[i],?_,?_,?_,hnewalign⟩
  · refine ⟨by omega,by omega,?_,mono_snoc starts i (by omega) hm hlastlt,?_,?_,?_,?_,?_⟩
    · rw[read_append_left starts [i] 0 (by omega)];exact hfirst
    · rw[hnewlast];omega
    · rw[hnewlast];exact Or.inr (by omega)
    · intro k hk
      rw[hnewlen] at hk
      rw[read_append_left starts [i] k (by omega)]
      by_cases hko:k < Zlength starts-1
      · rw[read_append_left starts [i] (k+1) (by omega)];exact hcompleted k ⟨hk.1,hko⟩
      · have he:k=Zlength starts-1:=by omega
        rw[he,show Zlength starts-1+1=Zlength starts by omega,read_last];exact hbad
    · rw[hnewlast];exact hbnew
    · intro alt hp;exact (hnewalign (i+1) alt (by omega) hp).1
  · rw[hnewlast];exact hrnew
  · intro k hk
    rw[hnewlen] at hk
    rw[read_append_left starts [i] k (by omega)]
    by_cases hko:k < Zlength starts-1
    · rw[read_append_left starts [i] (k+1) (by omega)];exact hf k ⟨hk.1,hko⟩
    · have he:k=Zlength starts-1:=by omega
      rw[he,show Zlength starts-1+1=Zlength starts by omega,read_last]
      intro hbadtrigger;exact (bad_iff_not_reachable x _).mp hbadtrigger ht

theorem aligned_complete (x:Int) (a:List Int) (segments:Int) (products:List Int)
    (hp:Pre x a) (h:ValuableAlignedHistory x a (Zlength a) segments products):Spec x a segments := by
  obtain ⟨starts,hc,hr,hf,ha⟩:=h
  obtain ⟨hl,hs,hfirst,hm,hlast,hend,hcompleted,hbad,hlower⟩:=hc
  have hal:1 ≤ Zlength a:=hp.2.1.1
  have hlastlt:Znth (Zlength starts-1) starts 0 < Zlength a:=by
    rcases hend with ⟨he,_⟩|⟨_,hh⟩ <;> omega
  have hnewlen:=length_snoc starts (Zlength a)
  refine ⟨starts++[Zlength a],⟨by omega,?_,?_,mono_snoc starts (Zlength a) (by omega) hm hlastlt,?_⟩,by omega,?_⟩
  · rw[read_append_left starts [Zlength a] 0 (by omega)];exact hfirst
  · rw[hnewlen,show Zlength starts+1-1=Zlength starts by omega,read_last]
  · intro k hk
    rw[hnewlen] at hk
    rw[read_append_left starts [Zlength a] k (by omega)]
    by_cases hko:k < Zlength starts-1
    · rw[read_append_left starts [Zlength a] (k+1) (by omega)];exact hcompleted k ⟨hk.1,hko⟩
    · have he:k=Zlength starts-1:=by omega
      rw[he,show Zlength starts-1+1=Zlength starts by omega,read_last];exact hbad
  · intro alt halt
    have hh:BadPartition x (sublist 0 (Zlength a) a) alt:=by rw[sublist_self a (Zlength a) rfl];exact halt
    exact (ha (Zlength a) alt (by omega) hh).1



theorem closure_extend (x:Int) (seg:List Int) (v:Int) (base:List Int) (j:Int) (products:List Int) (reaches p:Int)
    (hj:0 ≤ j ∧ j < Zlength base) (he:p=Znth j base 0*v) (hp:1 ≤ p ∧ p ≤ x) (hd:∃k,x=p*k)
    (hc:ValuableClosureState x seg v base j products reaches)
    (new:List Int) (hnd:new.Nodup) (hm:∀r,r∈new ↔ r∈products ∨ r=p):
    ValuableClosureState x seg v base (j+1) new (if p=x then 1 else reaches) := by
  have hprefix:=slice_snoc base 0 j (by omega)
  obtain ⟨hr,_,hmold,hflag⟩:=hc
  refine ⟨hr,hnd,?_,?_⟩
  · intro r
    rw[hm r,hmold r,hprefix]
    constructor
    · rintro ((hb|⟨q,hq,hfacts⟩)|rfl)
      · exact Or.inl hb
      · exact Or.inr ⟨q,List.mem_append_left _ hq,hfacts⟩
      · exact Or.inr ⟨Znth j base 0,List.mem_append_right _ (List.mem_singleton.mpr rfl),he,hp,hd⟩
    · rintro (hb|⟨q,hq,hfacts⟩)
      · exact Or.inl (Or.inl hb)
      · rcases List.mem_append.mp hq with hq|hq
        · exact Or.inl (Or.inr ⟨q,hq,hfacts⟩)
        · have hq':q=Znth j base 0:=List.mem_singleton.mp hq
          exact Or.inr (by rw[hfacts.1,hq',←he])
  · rw[hprefix]
    by_cases hpx:p=x
    · rw[if_pos hpx];exact Or.inl ⟨rfl,Znth j base 0,List.mem_append_right _ (List.mem_singleton.mpr rfl),he.symm.trans hpx⟩
    · rw[if_neg hpx]
      rcases hflag with ⟨ho,q,hq,hqx⟩|⟨hz,hno⟩
      · exact Or.inl ⟨ho,q,List.mem_append_left _ hq,hqx⟩
      · right;refine ⟨hz,?_⟩
        intro q hq
        rcases List.mem_append.mp hq with hq|hq
        · exact hno q hq
        · have hq':q=Znth j base 0:=List.mem_singleton.mp hq
          rw[hq',←he];exact hpx

theorem closure_append (x:Int) (seg:List Int) (v:Int) (base:List Int) (j:Int) (products:List Int) (reaches p:Int)
    (hj:0 ≤ j ∧ j < Zlength base) (he:p=Znth j base 0*v) (hp:1 ≤ p ∧ p ≤ x) (hd:∃k,x=p*k)
    (hn:p∉products) (hc:ValuableClosureState x seg v base j products reaches):
    ValuableClosureState x seg v base (j+1) (products++[p]) (if p=x then 1 else reaches) := by
  apply closure_extend x seg v base j products reaches p hj he hp hd hc
  · rw[List.nodup_append];refine ⟨hc.2.1,List.nodup_singleton _,?_⟩
    intro q hq r hr heq;have hr':r=p:=List.mem_singleton.mp hr;exact hn (by simpa only[heq,hr'] using hq)
  · intro r;simp only[List.mem_append,List.mem_singleton]

theorem closure_duplicate (x:Int) (seg:List Int) (v:Int) (base:List Int) (j:Int) (products:List Int) (reaches p:Int)
    (hj:0 ≤ j ∧ j < Zlength base) (he:p=Znth j base 0*v)
    (hm:p∈products) (hc:ValuableClosureState x seg v base j products reaches):
    ValuableClosureState x seg v base (j+1) products (if p=x then 1 else reaches) := by
  have hp:=closure_products_bounds x seg v base j products reaches hc p hm
  have hd:∃k,x=p*k:=by
    rcases (hc.2.2.1 p).mp hm with hold|⟨q,hq,he,hb,hd⟩
    · exact ((hc.1.2 p).mp hold).2.1
    · exact hd
  apply closure_extend x seg v base j products reaches p hj he hp hd hc products hc.2.1
  intro r;constructor
  · exact Or.inl
  · rintro (hr|rfl);exact hr;exact hm

theorem rem_zero_divides (x v:Int) (h:Z.rem x v=0):∃k,x=v*k := by
  change Int.tmod x v=0 at h
  exact Int.dvd_of_tmod_eq_zero h

theorem divides_rem_zero (x v:Int) (h:∃k,x=v*k):Z.rem x v=0 := by
  exact Int.tmod_eq_zero_of_dvd h

theorem closure_skip (x:Int) (seg:List Int) (v:Int) (base:List Int) (j:Int) (products:List Int) (reaches:Int)
    (hj:0 ≤ j ∧ j < Zlength base) (hc:ValuableClosureState x seg v base j products reaches)
    (hbad:x < Znth j base 0*v ∨ Z.rem x (Znth j base 0*v)≠0):
    ValuableClosureState x seg v base (j+1) products reaches := by
  have hprefix:=slice_snoc base 0 j (by omega)
  obtain ⟨hr,hnd,hm,hflag⟩:=hc
  have hne:Znth j base 0*v≠x:=by
    intro he
    rcases hbad with hh|hh
    · omega
    · exact hh (divides_rem_zero x _ ⟨1,by omega⟩)
  refine ⟨hr,hnd,?_,?_⟩
  · intro p;rw[hm p,hprefix]
    constructor
    · rintro (hb|⟨q,hq,hfacts⟩)
      · exact Or.inl hb
      · exact Or.inr ⟨q,List.mem_append_left _ hq,hfacts⟩
    · rintro (hb|⟨q,hq,he,hp,hd⟩)
      · exact Or.inl hb
      · rcases List.mem_append.mp hq with hq|hq
        · exact Or.inr ⟨q,hq,he,hp,hd⟩
        · have hq':q=Znth j base 0:=List.mem_singleton.mp hq
          rw[hq'] at he
          rcases hbad with hh|hh
          · omega
          · exact False.elim (hh (divides_rem_zero x _ (by rw[←he];exact hd)))
  · rw[hprefix]
    rcases hflag with ⟨ho,q,hq,hqx⟩|⟨hz,hno⟩
    · exact Or.inl ⟨ho,q,List.mem_append_left _ hq,hqx⟩
    · right;refine ⟨hz,?_⟩
      intro q hq
      rcases List.mem_append.mp hq with hq|hq
      · exact hno q hq
      · have hq':q=Znth j base 0:=List.mem_singleton.mp hq
        rw[hq'];exact hne

theorem nodup_bounded_length (x:Int) (products:List Int) (hx:0 ≤ x) (hn:products.Nodup)
    (hb:∀p∈products,1 ≤ p ∧ p ≤ x):Zlength products ≤ x := by
  have hsub:products.toFinset⊆Finset.Icc 1 x:=by
    intro p hp;exact Finset.mem_Icc.mpr (hb p (List.mem_toFinset.mp hp))
  have hh:=Finset.card_le_card hsub
  rw[List.toFinset_card_of_nodup hn,Int.card_Icc] at hh
  change (products.length:Int) ≤ x
  omega

theorem replace_length (a:List Int) (i v:Int):Zlength (replace_Znth i v a)=Zlength a := by
  exact AUXLib.Zlength_replace_Znth a i v

theorem bitmap_clear_step (x:Int) (products bitmap:List Int) (j:Int)
    (hj:0 ≤ j ∧ j < Zlength products) (hl:Zlength bitmap=x+1) (hn:products.Nodup)
    (hb:∀k,0 ≤ k ∧ k < Zlength products → 1 ≤ Znth k products 0 ∧ Znth k products 0 ≤ x)
    (hc:ValuableClearingState x products j bitmap):
    ValuableClearingState x products (j+1) (replace_Znth (Znth j products 0) 0 bitmap) := by
  have hs:sublist j (Zlength products) products=Znth j products 0::sublist (j+1) (Zlength products) products:=by
    rw[sublist_split j (Zlength products) (j+1) products (by omega) (by omega),sublist_single 0 j products hj]
    rfl
  have hns:(sublist j (Zlength products) products).Nodup:=hn.sublist (slice_sublist _ _ _)
  rw[hs,List.nodup_cons] at hns
  have hpb:=hb j hj
  intro p hp
  by_cases he:p=Znth j products 0
  · subst p
    rw[Znth_replace_Znth_Same 0 bitmap _ 0 (by omega),if_neg hns.1]
  · rw[Znth_replace_Znth_Diff 0 bitmap _ p 0 (by omega) (by omega) (Ne.symm he)]
    have hh:=hc p hp
    rw[hs] at hh
    simpa only[List.mem_cons,he,false_or] using hh

theorem bitmap_reset (x:Int) (products bitmap:List Int) (hx:1 ≤ x) (hl:Zlength bitmap=x+1)
    (hc:ValuableClearingState x products (Zlength products) bitmap):
    ValuableBitmap x [1] (replace_Znth 1 1 bitmap) := by
  have hh:ValuableBitmap x [] bitmap:=by
    unfold ValuableClearingState at hc
    rw[Zsublist_nil products (Zlength products) (Zlength products) (le_refl _)] at hc
    exact hc
  exact bitmap_append x [] bitmap 1 hh (by omega) hl



theorem bitmap_initial (x:Int) (hx:2 ≤ x):
    Zlength (replace_Znth 1 1 (repeat_Z (0:Int) (x+1)))=x+1 ∧
    ValuableBitmap x [1] (replace_Znth 1 1 (repeat_Z 0 (x+1))) := by
  have hl:Zlength (repeat_Z (0:Int) (x+1))=x+1:=by
    unfold Zlength repeat_Z
    rw[List.length_replicate]
    change ((x+1).toNat:Int)=x+1
    omega
  refine ⟨by rw[replace_length,hl],?_⟩
  have hh:ValuableBitmap x [] (repeat_Z 0 (x+1)):=by
    intro p hp
    have he:Znth p (repeat_Z (0:Int) (x+1)) 0=0:=Znth_repeat 0 (x+1).toNat p
    simpa only[List.not_mem_nil,if_false] using he
  exact bitmap_append x [] (repeat_Z 0 (x+1)) 1 hh (by omega) hl

theorem quot_product_bound (x v q:Int) (hx:0 ≤ x) (hv:0 < v) (hq:q ≤ Z.quot x v):q*v ≤ x := by
  have hquot:Z.quot x v=x/v:=Int.tdiv_eq_ediv_of_nonneg hx
  rw[hquot] at hq
  have hm:=Int.emod_nonneg x (by omega : v≠0)
  have he:=Int.ediv_add_emod x v
  nlinarith

theorem quot_product_strict (x v q:Int) (hx:0 ≤ x) (hv:0 < v) (hq:Z.quot x v < q):x < q*v := by
  have hquot:Z.quot x v=x/v:=Int.tdiv_eq_ediv_of_nonneg hx
  rw[hquot] at hq
  have hm:=Int.emod_lt_of_pos x hv
  have he:=Int.ediv_add_emod x v
  have hgap:x/v+1 ≤ q:=by omega
  nlinarith

theorem remainder_divisor_bound (x v:Int) (hx:0 < x) (hv:0 < v) (hr:Z.rem x v=0):v ≤ x := by
  have hd: v∣x:=rem_zero_divides x v hr
  exact Int.le_of_dvd hx hd

theorem base_read (base products:List Int) (old j:Int) (he:base=sublist 0 old products)
    (hj:0 ≤ j ∧ j < old):Znth j base 0=Znth j products 0 := by
  rw[he]
  have hh:=ListLib.Znth_sublist 0 0 j old products (le_refl (0:Int)) (by omega)
  simpa only[Int.sub_zero,Int.add_zero] using hh

theorem base_append (base products:List Int) (old p:Int) (he:base=sublist 0 old products)
    (ho:0 ≤ old ∧ old ≤ Zlength products):base=sublist 0 old (products++[p]) := by
  have hh:sublist 0 old (products++[p])=sublist 0 old products:=
    ListLib.sublist_split_app_l 0 old products [p] ⟨le_refl _,ho.1⟩ ho.2
  rw[hh];exact he

theorem closure_to_no_cut (x:Int) (a:List Int) (i segments:Int) (old new shadow:List Int) (v:Int)
    (hx:2 ≤ x) (hi:0 ≤ i ∧ i < Zlength a) (hv:1 ≤ v) (he:v=Znth i a 0)
    (h:ValuableAlignedHistory x a i segments old)
    (hc:ValuableClosureState x shadow v old (Zlength old) new 0):ValuableAlignedHistory x a (i+1) segments new := by
  apply aligned_no_cut x a i segments old new hi h
  intro starts hcuts hreach
  have hlast:=hcuts.2.2.2.2.1
  have hb:=hcuts.2.2.2.2.2.2.2.1
  rw[slice_snoc a _ i (by omega),←he]
  have hh:=closure_complete x _ shadow v old new 0 hx hv hc hreach hb
  exact ⟨hh.1,hh.2.1 rfl⟩

theorem skip_no_cut (x:Int) (a:List Int) (i segments:Int) (products:List Int)
    (hx:2 ≤ x) (hi:0 ≤ i ∧ i < Zlength a) (h:ValuableAlignedHistory x a i segments products)
    (hn:Z.rem x (Znth i a 0)≠0):ValuableAlignedHistory x a (i+1) segments products := by
  apply aligned_no_cut x a i segments products products hi h
  intro starts hcuts hreach
  have hlast:=hcuts.2.2.2.2.1
  have hb:=hcuts.2.2.2.2.2.2.2.1
  rw[slice_snoc a _ i (by omega)]
  have hh:=table_nondivisible x _ products (Znth i a 0) hreach hn
  refine ⟨hh,table_absent_bad x _ products (by omega) hh ?_⟩
  intro hmem
  exact (bad_iff_not_reachable x _).mp hb ((hreach.2 x).mp hmem).2.2

theorem closure_to_cut (x:Int) (a:List Int) (i segments:Int) (old products new shadow:List Int) (v:Int)
    (hp:Pre x a) (hi:0 ≤ i ∧ i < Zlength a) (hv:1 ≤ v) (he:v=Znth i a 0)
    (h:ValuableAlignedHistory x a i segments old)
    (hc:ValuableClosureState x shadow v old (Zlength old) products 1)
    (hr:ReachableDivisorProducts x [v] new):ValuableAlignedHistory x a (i+1) (segments+1) new := by
  have hvx:v≠x:=by
    have hh:=hp.2.2.mem (read_mem a i hi)
    rw[←he] at hh;exact hh.2
  apply aligned_cut x a i segments old new hi h
  · intro starts hcuts hreach
    have hlast:=hcuts.2.2.2.2.1
    have hb:=hcuts.2.2.2.2.2.2.2.1
    rw[slice_snoc a _ i (by omega),←he]
    have hh:=closure_complete x _ shadow v old products 1 hp.1.1 hv hc hreach hb
    exact Classical.byContradiction (fun hn=>hh.2.2 rfl ((bad_iff_not_reachable x _).mpr hn))
  · rw[sublist_single 0 i a hi,←he];exact hr
  · rw[sublist_single 0 i a hi,←he];exact bad_singleton x v hp.1.1 hvx

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P064_1992F_valuable_cards_lib
