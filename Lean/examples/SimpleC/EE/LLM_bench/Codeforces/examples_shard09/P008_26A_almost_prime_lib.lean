import SimpleC.SL.LeanPrinterPrelude
import AUXLib.Prime
import SumLib.ZRect
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib
open AUXLib
noncomputable local instance (P : Prop) : Decidable P := Classical.propDecidable P
theorem fold_ones {A : Type} (xs : List A) : xs.foldr (fun _ (acc : Int)=>1+acc) 0=(xs.length:Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.foldr_cons,List.length_cons,ih];omega

theorem card_bijection {A B : Type} (P : A→Prop) (Q : B→Prop) [SumLib.Finite P] [SumLib.Finite Q]
    (f : A→B) (g : B→A) (hf : ∀ x,P x → Q (f x)) (hg : ∀ y,Q y → P (g y))
    (hgf : ∀ x,P x → g (f x)=x) (hfg : ∀ y,Q y → f (g y)=y) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) := by
  let xs:=SumLib.enum (P:=P)
  let ys:=SumLib.enum (P:=Q)
  have hnd : (xs.map f).Nodup := List.Nodup.map_on (fun x hx y hy he=>by
    have hx':= (SumLib.enum_ok x).mpr hx
    have hy':= (SumLib.enum_ok y).mpr hy
    rw [←hgf x hx',←hgf y hy',he]) SumLib.enum_nodup
  have hm : ∀ y,y∈xs.map f ↔ y∈ys := by
    intro y
    constructor
    · rintro hy
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hy
      exact (SumLib.enum_ok _).mp (hf x ((SumLib.enum_ok x).mpr hx))
    · intro hy
      have hy':=(SumLib.enum_ok y).mpr hy
      exact List.mem_map.mpr ⟨g y,(SumLib.enum_ok _).mp (hg y hy'),hfg y hy'⟩
  have h1 := List.Subperm.length_le (List.subperm_of_subset hnd (fun y hy=>(hm y).mp hy))
  have h2 := List.Subperm.length_le (List.subperm_of_subset (show ys.Nodup from SumLib.enum_nodup) (fun y hy=>(hm y).mpr hy))
  unfold SumLib.sum
  rw [fold_ones,fold_ones]
  change (xs.length:Int)=(ys.length:Int)
  rw [List.length_map] at h1 h2
  omega
theorem card_ext {A : Type} (P Q : A→Prop) [SumLib.Finite P] [SumLib.Finite Q] (he : ∀ x,P x ↔ Q x) :
    SumLib.sum P (fun _=>1)=SumLib.sum Q (fun _=>1) :=
  card_bijection P Q id id (fun x=>(he x).mp) (fun x=>(he x).mpr) (fun _ _=>rfl) (fun _ _=>rfl)
theorem card_empty {A : Type} (P : A→Prop) [SumLib.Finite P] (he : ∀ x,¬P x) : SumLib.sum P (fun _=>1)=0 := by
  have hn : SumLib.enum (P:=P)=[] := by
    cases h:SumLib.enum (P:=P) with
    | nil => rfl
    | cons x xs =>
      have hx : x∈SumLib.enum (P:=P) := by rw[h];exact List.mem_cons_self
      exact False.elim (he x ((SumLib.enum_ok x).mpr hx))
  unfold SumLib.sum
  rw [hn]
  rfl
theorem fold_filter_ones {A : Type} (xs : List A) (P : A→Prop) :
    (xs.filter (fun x=>decide (P x))).foldr (fun _ (acc : Int)=>1+acc) 0=
      xs.foldr (fun x acc=>(if P x then 1 else 0)+acc) 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : P x
    · simp only [List.filter_cons,h,decide_true,↓reduceIte,List.foldr_cons,ih]
    · simp only [List.filter_cons,h,decide_false,Bool.false_eq_true,↓reduceIte,List.foldr_cons,ih,Int.zero_add]
theorem count_as_sum (lo hi : Int) (P : Int→Prop) :
    SumLib.sum (fun i : Int=>(lo≤i ∧ i<hi) ∧ P i) (fun _=>1)=
      SumLib.sum (fun i : Int=>lo≤i ∧ i<hi) (fun i=>if P i then 1 else 0) := by
  exact fold_filter_ones (SumLib.Zrange lo hi) P

def Pre (_n : Int) : Prop := True
def AlmostPrime (x : Int) : Prop := ∃ p q,AUXLib.Prime.prime p ∧ AUXLib.Prime.prime q ∧ p≠q ∧ p∣x ∧ q∣x ∧
  ∀ r,AUXLib.Prime.prime r → r∣x → r=p ∨ r=q
noncomputable def Spec (n out : Int) : Prop := out=SumLib.sum (fun x:Int=>(1≤x ∧ x<n+1) ∧ AlmostPrime x) (fun _=>1)
def MinFactor (q : Int) : Prop := ∀ a b,(2≤a ∧ q=a*b) → q≤a
def PosDiv (q x : Int) : Prop := ∃ k,1≤k ∧ x=q*k
def OuterPred (p x q : Int) : Prop := ((2≤q ∧ q<p) ∧ MinFactor q) ∧ PosDiv q x
def InnerPred (p m x q : Int) : Prop := ((2≤q ∧ MinFactor q) ∧ PosDiv q x) ∧ (q<p ∨ (q=p ∧ x<m))
def Enumerates (c : Int) (P : Int→Prop) : Prop :=
  ∃ ps : List Int,((Zlength ps=c ∧ ps.Nodup) ∧ (∀ q,q∈ps → P q)) ∧ (∀ q,P q → q∈ps)
def Outer (n p : Int) (counts : List Int) : Prop :=
  ∀ x,(1≤x ∧ x≤n) → (0≤Znth x counts 0 ∧ Znth x counts 0≤p-2) ∧ Enumerates (Znth x counts 0) (OuterPred p x)
def Inner (n p m : Int) (counts : List Int) : Prop :=
  ∀ x,(1≤x ∧ x≤n) → (0≤Znth x counts 0 ∧ Znth x counts 0≤p-1) ∧ Enumerates (Znth x counts 0) (InnerPred p m x)

theorem prime_iff (q : Int) : (2≤q ∧ MinFactor q) ↔ AUXLib.Prime.prime q := by
  constructor
  · rintro ⟨hq,hmin⟩
    apply (AUXLib.Prime.prime_alt q).mp
    refine ⟨by omega,?_⟩
    rintro d hd ⟨b,hb⟩
    have hh:=hmin d b ⟨by omega,by nlinarith⟩
    omega
  · intro hq
    have hpos:=AUXLib.Prime.prime_ge_2 q hq
    refine ⟨hpos,?_⟩
    intro a b hh
    have hd : Z.divide a q := ⟨b,by nlinarith [hh.2]⟩
    rcases AUXLib.Prime.prime_divisors q hq a hd with h|h|h|h <;> omega
theorem factor_nat (k : Nat) (hk : 2≤(k:Int)) : ∃ q,2≤q ∧ MinFactor q ∧ PosDiv q k := by
  classical
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases hmin : MinFactor k
    · exact ⟨k,hk,hmin,1,by omega,by omega⟩
    · have hex : ∃ a b : Int,2≤a ∧ (k:Int)=a*b ∧ a<(k:Int) := by
        by_contra! hn
        apply hmin
        intro a b hh
        exact hn a b hh.1 hh.2
      obtain ⟨a,b,ha,he,ha'⟩:=hex
      have hb : 1≤b := by nlinarith
      have hae : (a.toNat:Int)=a := Int.toNat_of_nonneg (by omega)
      obtain ⟨q,hq,hqm,c,hc,hac⟩:=ih a.toNat (by omega) (by omega)
      rw[hae] at hac
      refine ⟨q,hq,hqm,c*b,by nlinarith,?_⟩
      calc
        (k:Int)=a*b := he
        _=(q*c)*b := congrArg (fun z=>z*b) hac
        _=q*(c*b) := mul_assoc _ _ _
theorem factor (z : Int) (hz : 2≤z) : ∃ q,2≤q ∧ MinFactor q ∧ PosDiv q z := by
  have he : (z.toNat:Int)=z := Int.toNat_of_nonneg (by omega)
  have hh:=factor_nat z.toNat (by omega)
  rw[he] at hh
  exact hh
theorem enum_ext (c : Int) (P Q : Int→Prop) (he : ∀ q,P q ↔ Q q) (h : Enumerates c P) : Enumerates c Q := by
  obtain ⟨ps,hp,hall⟩:=h
  exact ⟨ps,⟨hp.1,fun q hq=>(he q).mp (hp.2 q hq)⟩,fun q hq=>hall q ((he q).mpr hq)⟩
theorem outer_zero (n : Int) : Outer n 2 (List.replicate 3005 0) := by
  intro x hx
  rw[Znth_repeat 0 3005 x]
  refine ⟨by omega,[],⟨⟨rfl,List.nodup_nil⟩,?_⟩,?_⟩
  · intro q hq;cases hq
  · rintro q ⟨⟨hq,_⟩,_⟩;omega
theorem outer_prime (n p : Int) (counts : List Int) (hp : 2≤p ∧ p≤n) (h : Outer n p counts)
    (hz : Znth p counts 0=0) : MinFactor p := by
  obtain ⟨_,ps,⟨⟨hlen,hnd⟩,hsound⟩,hcomplete⟩:=h p (by omega)
  have hnil : ps=[] := by
    rw[hz] at hlen
    apply List.length_eq_zero_iff.mp
    change (ps.length:Int)=0 at hlen
    omega
  intro a b hh
  by_contra hn
  obtain ⟨q,hq,hqm,c,hc,hac⟩:=factor a hh.1
  have hb : 1≤b := by nlinarith [hh.2]
  have hqa : q≤a := by nlinarith
  have hmem:=hcomplete q ⟨⟨⟨hq,by omega⟩,hqm⟩,c*b,by nlinarith,by nlinarith [hh.2]⟩
  rw[hnil] at hmem
  cases hmem
theorem outer_notprime (n p : Int) (counts : List Int) (hp : 2≤p ∧ p≤n) (h : Outer n p counts)
    (hz : Znth p counts 0≠0) : ¬MinFactor p := by
  intro hmin
  obtain ⟨_,ps,⟨⟨hlen,hnd⟩,hsound⟩,hcomplete⟩:=h p (by omega)
  cases ps with
  | nil => exact hz hlen.symm
  | cons q ps =>
    obtain ⟨⟨hq,hqm⟩,k,hk,hpk⟩:=hsound q List.mem_cons_self
    have hh:=hmin q k ⟨hq.1,hpk⟩
    omega
theorem inner_start (n p : Int) (counts : List Int) (hp : 2≤p) (h : Outer n p counts) : Inner n p p counts := by
  intro x hx
  obtain ⟨hb,he⟩:=h x hx
  refine ⟨by omega,enum_ext _ _ _ ?_ he⟩
  intro q
  constructor
  · rintro ⟨⟨hq,hm⟩,hd⟩;exact ⟨⟨⟨hq.1,hm⟩,hd⟩,Or.inl hq.2⟩
  · rintro ⟨⟨⟨hq,hm⟩,hd⟩,hr⟩
    refine ⟨⟨⟨hq,?_⟩,hm⟩,hd⟩
    obtain ⟨k,hk,he⟩:=hd
    rcases hr with hr|⟨rfl,hr⟩
    · exact hr
    · nlinarith
theorem outer_skip (n p : Int) (counts : List Int) (hnot : ¬MinFactor p) (h : Outer n p counts) : Outer n (p+1) counts := by
  intro x hx
  obtain ⟨hb,he⟩:=h x hx
  refine ⟨by omega,enum_ext _ _ _ ?_ he⟩
  intro q
  constructor
  · rintro ⟨⟨hq,hm⟩,hd⟩;exact ⟨⟨⟨hq.1,by omega⟩,hm⟩,hd⟩
  · rintro ⟨⟨hq,hm⟩,hd⟩
    have hne : q≠p := fun he=>hnot (he ▸ hm)
    exact ⟨⟨⟨hq.1,by omega⟩,hm⟩,hd⟩
theorem inner_finish (n p m : Int) (counts : List Int) (hm : n<m) (h : Inner n p m counts) : Outer n (p+1) counts := by
  intro x hx
  obtain ⟨hb,he⟩:=h x hx
  refine ⟨by omega,enum_ext _ _ _ ?_ he⟩
  intro q
  constructor
  · rintro ⟨⟨⟨hq,hmin⟩,hd⟩,hr⟩;exact ⟨⟨⟨hq,by omega⟩,hmin⟩,hd⟩
  · rintro ⟨⟨hq,hmin⟩,hd⟩
    exact ⟨⟨⟨hq.1,hmin⟩,hd⟩,by omega⟩

theorem enum_bound (p c : Int) (P : Int→Prop) (hp : 2≤p) (h : Enumerates c P)
    (hb : ∀ q,P q → 2≤q ∧ q<p) : c≤p-2 := by
  obtain ⟨ps,⟨⟨hlen,hnd⟩,hs⟩,hc⟩:=h
  have hsub:=List.Subperm.length_le (List.subperm_of_subset hnd (fun q hq=>(SumLib.In_Zrange 2 p q).mp (hb q (hs q hq))))
  have hr : ((SumLib.Zrange 2 p).length:Int)=p-2 := by
    rw[←fold_ones]
    change SumLib.sum (fun q:Int=>2≤q ∧ q<p) (fun _=>1)=p-2
    rw[SumLib.sum_Z_range_const 2 p 1 hp,Int.mul_one]
  change (ps.length:Int)=c at hlen
  omega
theorem inner_step (n p m t : Int) (counts : List Int) (hp : 2≤p) (hprime : MinFactor p)
    (hm : 1≤m ∧ m≤n) (ht : 1≤t) (he : m=p*t) (hlen : n<Zlength counts)
    (h : Inner n p m counts) : Inner n p (m+p) (replace_Znth m (Znth m counts 0+1) counts) := by
  intro x hx
  obtain ⟨hb,hen⟩:=h x hx
  by_cases hxm : x=m
  · subst x
    rw[Znth_replace_Znth_Same 0 counts m _ (by omega)]
    have hbound:=enum_bound p (Znth m counts 0) (InnerPred p m m) hp hen (by
      rintro q ⟨⟨hq,hd⟩,hr⟩
      exact ⟨hq.1,by omega⟩)
    obtain ⟨ps,⟨⟨hl,hnd⟩,hs⟩,hc⟩:=hen
    have hnot : p∉ps := by intro hmem;have hh:=(hs p hmem).2;omega
    refine ⟨by omega,p::ps,⟨⟨?_,List.nodup_cons.mpr ⟨hnot,hnd⟩⟩,?_⟩,?_⟩
    · rw[Zlength_cons,hl]
    · intro q hmem
      rcases List.mem_cons.mp hmem with rfl|hmem
      · exact ⟨⟨⟨hp,hprime⟩,t,ht,he⟩,Or.inr ⟨rfl,by omega⟩⟩
      · obtain ⟨hf,hr⟩:=hs q hmem
        exact ⟨hf,by omega⟩
    · intro q hq
      by_cases heq : q=p
      · exact List.mem_cons.mpr (Or.inl heq)
      · exact List.mem_cons.mpr (Or.inr (hc q ⟨hq.1,by have hr:=hq.2;omega⟩))
  · rw[Znth_replace_Znth_Diff 0 counts m x _ (by omega) (by omega) (Ne.symm hxm)]
    refine ⟨hb,enum_ext _ _ _ ?_ hen⟩
    intro q
    constructor
    · rintro ⟨hf,hr⟩;exact ⟨hf,by omega⟩
    · rintro ⟨hf,hr⟩
      refine ⟨hf,?_⟩
      rcases hr with hr|⟨rfl,hr⟩
      · exact Or.inl hr
      · obtain ⟨k,hk,hxk⟩:=hf.2
        have hne : k≠t := by intro heq;apply hxm;rw[hxk,heq,he]
        have hkt : k<t+1 := by nlinarith
        have hlt : k<t := by omega
        exact Or.inr ⟨rfl,by nlinarith⟩
theorem enum_two_iff (c : Int) (P : Int→Prop) (h : Enumerates c P) :
    c=2 ↔ ∃ p q,p≠q ∧ P p ∧ P q ∧ ∀ r,P r → r=p ∨ r=q := by
  obtain ⟨ps,⟨⟨hlen,hnd⟩,hs⟩,hc⟩:=h
  constructor
  · intro htwo
    have hl : ps.length=2 := by change (ps.length:Int)=c at hlen;omega
    obtain ⟨p,q,rfl⟩:=List.length_eq_two.mp hl
    refine ⟨p,q,?_,hs p List.mem_cons_self,hs q (List.mem_cons_of_mem p List.mem_cons_self),?_⟩
    · exact fun he=>(List.nodup_cons.mp hnd).1 (List.mem_singleton.mpr he)
    · intro r hr
      have hh:=hc r hr
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh
  · rintro ⟨p,q,hpq,hp,hq,hall⟩
    have hnd2 : [p,q].Nodup := List.nodup_cons.mpr ⟨fun hmem=>hpq (List.mem_singleton.mp hmem),List.nodup_singleton q⟩
    have h1 : ps.length≤([p,q] : List Int).length := List.Subperm.length_le (List.subperm_of_subset hnd (fun r hr=>by
      have hh:=hall r (hs r hr)
      simpa only [List.mem_cons,List.not_mem_nil,or_false] using hh))
    have h2:=List.Subperm.length_le (List.subperm_of_subset hnd2 (fun r hr=>by
      rcases List.mem_cons.mp hr with rfl|hr
      · exact hc _ hp
      · have he : r=q := by simpa only [List.mem_singleton] using hr
        exact he ▸ hc q hq))
    change (ps.length:Int)=c at hlen
    change ps.length≤2 at h1
    change 2≤ps.length at h2
    omega
theorem outer_classify (n : Int) (counts : List Int) (h : Outer n (n+1) counts) :
    ∀ x,(1≤x ∧ x≤n) → (0≤Znth x counts 0 ∧ Znth x counts 0≤n-1) ∧
      ((Znth x counts 0=2 ∧ AlmostPrime x) ∨ (Znth x counts 0≠2 ∧ ¬AlmostPrime x)) := by
  intro x hx
  obtain ⟨hb,he⟩:=h x hx
  have hall : Enumerates (Znth x counts 0) (fun q=>AUXLib.Prime.prime q ∧ q∣x) := enum_ext _ _ _ (by
    intro q
    constructor
    · rintro ⟨⟨hq,hm⟩,k,hk,hxk⟩;exact ⟨(prime_iff q).mp ⟨hq.1,hm⟩,k,hxk⟩
    · rintro ⟨hq,hd⟩
      have hp:=(prime_iff q).mpr hq
      have hqx:=Int.le_of_dvd (by omega : 0<x) hd
      obtain ⟨k,hxk⟩:=hd
      exact ⟨⟨⟨hp.1,by omega⟩,hp.2⟩,k,by nlinarith,hxk⟩) he
  have hiff : Znth x counts 0=2 ↔ AlmostPrime x := by
    rw[enum_two_iff _ _ hall]
    constructor
    · rintro ⟨p,q,hne,hp,hq,hr⟩
      exact ⟨p,q,hp.1,hq.1,hne,hp.2,hq.2,fun r hp hd=>hr r ⟨hp,hd⟩⟩
    · rintro ⟨p,q,hp,hq,hne,hpd,hqd,hr⟩
      exact ⟨p,q,hne,⟨hp,hpd⟩,⟨hq,hqd⟩,fun r hr'=>hr r hr'.1 hr'.2⟩
  refine ⟨by omega,?_⟩
  by_cases ht : Znth x counts 0=2
  · exact Or.inl ⟨ht,hiff.mp ht⟩
  · exact Or.inr ⟨ht,fun ha=>ht (hiff.mpr ha)⟩
theorem spec_zero : Spec 0 0 := by rfl
theorem spec_step (v c : Int) (hv : 1≤v) (h : Spec (v-1) c) :
    Spec v (c+if AlmostPrime v then 1 else 0) := by
  unfold Spec at *
  rw[count_as_sum,show v-1+1=v by omega] at h
  rw[count_as_sum,SumLib.sum_Z_range_extend_right 1 v _ hv,←h]

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P008_26A_almost_prime_lib
