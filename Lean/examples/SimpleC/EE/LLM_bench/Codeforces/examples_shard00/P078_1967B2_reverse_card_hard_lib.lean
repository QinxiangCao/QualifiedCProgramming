import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRect
import Mathlib.Data.List.Nodup
import Batteries.Data.List.Perm
import Mathlib.Data.Int.GCD
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib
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

noncomputable local instance finite_filter {A : Type} (P Q : A→Prop) [SumLib.Finite P] : SumLib.Finite (fun x=>P x ∧ Q x) where
  enum := (SumLib.enum (P:=P)).filter (fun x=>decide (Q x))
  enum_ok := by intro x;rw[List.mem_filter,decide_eq_true_eq,←SumLib.enum_ok]
  enum_nodup := SumLib.enum_nodup.filter _

def Pre (n m : Int) : Prop := (1≤n ∧ n≤2000000) ∧ (1≤m ∧ m≤2000000)
def RCgcd : Int→Int→Int := Z.gcd
def ValidPair (n m : Int) (ab : Int×Int) : Prop :=
  ((1≤ab.1 ∧ ab.1<n+1) ∧ (1≤ab.2 ∧ ab.2<m+1)) ∧ (ab.1+ab.2)∣ab.2*Z.gcd ab.1 ab.2
noncomputable instance finite_valid (n m : Int) : SumLib.Finite (ValidPair n m) := by
  unfold ValidPair
  exact finite_filter _ _
noncomputable def Spec (n m out : Int) : Prop := out=SumLib.sum (ValidPair n m) (fun _=>1)
def RCBefore (p q : Int) (ab : Int×Int) : Prop :=
  ab.1/Z.gcd ab.1 ab.2<p ∨ (ab.1/Z.gcd ab.1 ab.2=p ∧ ab.2/Z.gcd ab.1 ab.2<q)
noncomputable def RCProgress (n m p q ans : Int) : Prop :=
  ans=SumLib.sum (fun ab=>ValidPair n m ab ∧ RCBefore p q ab) (fun _=>1)
def RCFiber (n m p q : Int) (ab : Int×Int) : Prop :=
  ValidPair n m ab ∧ (ab.1/Z.gcd ab.1 ab.2=p ∧ ab.2/Z.gcd ab.1 ab.2=q)
def RCRay (p q t : Int) : Int×Int := (t*p*(p+q),t*q*(p+q))

theorem gcd_step (a b : Int) (hb : b≠0) : RCgcd b (Z.rem a b)=RCgcd a b := by
  unfold RCgcd
  rw[Z.gcd_comm b,Z.gcd_rem a b hb,Z.gcd_comm b a]
theorem gcd_finish (a : Int) (ha : 0≤a) : RCgcd a 0=a := by
  exact (Z.gcd_0_r a).trans (Int.natAbs_of_nonneg ha)
theorem gcd_div_eq (a b : Int) : Z.div a (Z.gcd a b)=a/Z.gcd a b := by
  exact Int.fdiv_eq_ediv_of_nonneg a (Z.gcd_nonneg a b)
theorem ray_gcd (p q t : Int) (hpos : 0≤t*(p+q)) (hcop : Z.gcd p q=1) :
    Z.gcd (t*p*(p+q)) (t*q*(p+q))=t*(p+q) := by
  rw[show t*p*(p+q)=(t*(p+q))*p by ring,show t*q*(p+q)=(t*(p+q))*q by ring]
  unfold Z.gcd at *
  have hn : Int.gcd p q=1 := Int.ofNat_inj.mp hcop
  rw[Int.gcd_mul_left,hn,Nat.mul_one]
  exact Int.natAbs_of_nonneg hpos
theorem primitive (a b : Int) (ha : 1≤a) (hb : 1≤b) :
    1≤Z.gcd a b ∧ 1≤a/Z.gcd a b ∧ 1≤b/Z.gcd a b ∧
    a=Z.gcd a b*(a/Z.gcd a b) ∧ b=Z.gcd a b*(b/Z.gcd a b) ∧
    Z.gcd (a/Z.gcd a b) (b/Z.gcd a b)=1 := by
  have hg0:=Z.gcd_nonneg a b
  have hgn : Z.gcd a b≠0 := fun he=>by have hh:=Z.gcd_eq_0_l a b he;omega
  have hg : 1≤Z.gcd a b := by omega
  have ea : a=Z.gcd a b*(a/Z.gcd a b) := (Int.mul_ediv_cancel' (Int.gcd_dvd_left a b)).symm
  have eb : b=Z.gcd a b*(b/Z.gcd a b) := (Int.mul_ediv_cancel' (Int.gcd_dvd_right a b)).symm
  have hp : 1≤a/Z.gcd a b := by nlinarith
  have hq : 1≤b/Z.gcd a b := by nlinarith
  refine ⟨hg,hp,hq,ea,eb,?_⟩
  change (Int.gcd (a/(Int.gcd a b:Int)) (b/(Int.gcd a b:Int)) : Int)=1
  rw[Int.gcd_ediv_gcd_ediv_gcd_of_ne_zero_left (by omega : a≠0)]
  rfl
theorem valid_ray (a b : Int) (ha : 1≤a) (hb : 1≤b) (hd : (a+b)∣b*Z.gcd a b) :
    ∃ t,1≤t ∧ a=t*(a/Z.gcd a b)*(a/Z.gcd a b+b/Z.gcd a b) ∧
      b=t*(b/Z.gcd a b)*(a/Z.gcd a b+b/Z.gcd a b) := by
  obtain ⟨hg,hp,hq,ea,eb,hcop⟩:=primitive a b ha hb
  let g:=Z.gcd a b
  let p:=a/g
  let q:=b/g
  have hd' : (p+q)∣q*g := by
    obtain ⟨k,hk⟩:=hd
    refine ⟨k,?_⟩
    change a=g*p at ea
    change b=g*q at eb
    change 1≤g at hg
    change b*g=(a+b)*k at hk
    have hcancel : g*(q*g)=g*((p+q)*k) := by
      calc
        g*(q*g)=(g*q)*g := by ring
        _=b*g := congrArg (fun z=>z*g) eb.symm
        _=(a+b)*k := hk
        _=(g*p+g*q)*k := congrArg (fun z=>z*k) (congrArg₂ (·+·) ea eb)
        _=g*((p+q)*k) := by ring
    exact (mul_left_cancel₀ (by omega : g≠0) hcancel)
  have hsum : Int.gcd (p+q) q=1 := by
    rw[Int.gcd_add_self_left]
    exact Int.ofNat_inj.mp hcop
  obtain ⟨t,ht⟩:=Int.dvd_of_dvd_mul_right_of_gcd_one hd' hsum
  change g=(p+q)*t at ht
  change 1≤p at hp
  change 1≤q at hq
  have ht0 : 1≤t := by change 1≤g at hg;nlinarith
  refine ⟨t,ht0,?_,?_⟩
  · change a=t*p*(p+q);change a=g*p at ea;rw[ea,ht];ring
  · change b=t*q*(p+q);change b=g*q at eb;rw[eb,ht];ring
theorem ray_valid (p q t : Int) (hp : 1≤p) (hq : 1≤q) (ht : 1≤t) (hg : Z.gcd p q=1) :
    (t*p*(p+q)+t*q*(p+q))∣(t*q*(p+q))*Z.gcd (t*p*(p+q)) (t*q*(p+q)) := by
  rw[ray_gcd p q t (by nlinarith) hg]
  exact ⟨t*q,by ring⟩
theorem ray_coordinates (p q t : Int) (hp : 1≤p) (hq : 1≤q) (ht : 1≤t) (hg : Z.gcd p q=1) :
    (RCRay p q t).1/Z.gcd (RCRay p q t).1 (RCRay p q t).2=p ∧
    (RCRay p q t).2/Z.gcd (RCRay p q t).1 (RCRay p q t).2=q := by
  unfold RCRay
  dsimp only
  rw[ray_gcd p q t (by nlinarith) hg]
  rw[show t*p*(p+q)=p*(t*(p+q)) by ring,show t*q*(p+q)=q*(t*(p+q)) by ring]
  rw[Int.mul_ediv_cancel _ (by nlinarith : t*(p+q)≠0),Int.mul_ediv_cancel _ (by nlinarith : t*(p+q)≠0)]
  exact ⟨rfl,rfl⟩
theorem multiplier_bound (n m p q t : Int) (hp : 1≤p) (hq : 1≤q) :
    t≤min (n/p) (m/q)/(p+q) ↔ t*p*(p+q)≤n ∧ t*q*(p+q)≤m := by
  rw[Int.le_ediv_iff_mul_le (by omega : 0<p+q),le_min_iff,Int.le_ediv_iff_mul_le (by omega : 0<p),Int.le_ediv_iff_mul_le (by omega : 0<q)]
  rw[show t*(p+q)*p=t*p*(p+q) by ring,show t*(p+q)*q=t*q*(p+q) by ring]
theorem normalized_bounds (n m a b : Int) (ha : 1≤a ∧ a≤n) (hb : 1≤b ∧ b≤m)
    (hd : (a+b)∣b*Z.gcd a b) :
    (1≤a/Z.gcd a b ∧ 1≤b/Z.gcd a b) ∧
    (a/Z.gcd a b)*(a/Z.gcd a b)<n ∧ (b/Z.gcd a b)*(b/Z.gcd a b)<m := by
  obtain ⟨hg,hp,hq,_,_,_⟩:=primitive a b ha.1 hb.1
  obtain ⟨t,ht,ea,eb⟩:=valid_ray a b ha.1 hb.1 hd
  have hpa : (a/Z.gcd a b)*(a/Z.gcd a b+b/Z.gcd a b)≤a := by
    calc
      _≤t*((a/Z.gcd a b)*(a/Z.gcd a b+b/Z.gcd a b)) := by nlinarith [mul_pos (by omega : 0<a/Z.gcd a b) (by omega : 0<a/Z.gcd a b+b/Z.gcd a b)]
      _=a := (mul_assoc _ _ _).symm.trans ea.symm
  have hqb : (b/Z.gcd a b)*(a/Z.gcd a b+b/Z.gcd a b)≤b := by
    calc
      _≤t*((b/Z.gcd a b)*(a/Z.gcd a b+b/Z.gcd a b)) := by nlinarith [mul_pos (by omega : 0<b/Z.gcd a b) (by omega : 0<a/Z.gcd a b+b/Z.gcd a b)]
      _=b := (mul_assoc _ _ _).symm.trans eb.symm
  refine ⟨⟨hp,hq⟩,?_,?_⟩ <;> nlinarith [mul_pos (by omega : 0<a/Z.gcd a b) (by omega : 0<b/Z.gcd a b)]

noncomputable instance finite_fiber (n m p q : Int) : SumLib.Finite (RCFiber n m p q) := by
  unfold RCFiber
  exact finite_filter _ _

theorem fiber_iff (n m p q : Int) (ab : Int×Int) (hp : 1≤p) (hq : 1≤q) (hcop : Z.gcd p q=1) :
    RCFiber n m p q ab ↔ ∃ t,(1≤t ∧ t≤min (n/p) (m/q)/(p+q)) ∧ ab=RCRay p q t := by
  rcases ab with ⟨a,b⟩
  constructor
  · rintro ⟨⟨⟨ha,hb⟩,hd⟩,ep,eq⟩
    obtain ⟨t,ht,ea,eb⟩:=valid_ray a b ha.1 hb.1 hd
    change a/Z.gcd a b=p at ep
    change b/Z.gcd a b=q at eq
    rw[ep,eq] at ea eb
    refine ⟨t,⟨ht,(multiplier_bound n m p q t hp hq).mpr ⟨by omega,by omega⟩⟩,?_⟩
    exact Prod.ext ea eb
  · rintro ⟨t,⟨ht,hbound⟩,he⟩
    have hn:= (multiplier_bound n m p q t hp hq).mp hbound
    rw[he]
    refine ⟨⟨⟨?_,?_⟩,ray_valid p q t hp hq ht hcop⟩,ray_coordinates p q t hp hq ht hcop⟩
    · change 1≤t*p*(p+q) ∧ t*p*(p+q)<n+1
      constructor
      · have htp : 1≤t*p := by nlinarith
        nlinarith
      · omega
    · change 1≤t*q*(p+q) ∧ t*q*(p+q)<m+1
      constructor
      · have htq : 1≤t*q := by nlinarith
        nlinarith
      · omega
theorem ray_decode (p q t : Int) (hp : 1≤p) (hq : 1≤q) :
    (RCRay p q t).1/(p*(p+q))=t := by
  change t*p*(p+q)/(p*(p+q))=t
  rw[mul_assoc,Int.mul_ediv_cancel _ (by nlinarith : p*(p+q)≠0)]
theorem fiber_card (n m p q : Int) (hn : 1≤n) (hm : 1≤m) (hp : 1≤p) (hq : 1≤q)
    (hg : Z.gcd p q=1) : SumLib.sum (RCFiber n m p q) (fun _=>1)=min (n/p) (m/q)/(p+q) := by
  let lim:=min (n/p) (m/q)/(p+q)
  have hl : 0≤lim := Int.ediv_nonneg (le_min (Int.ediv_nonneg (by omega) (by omega)) (Int.ediv_nonneg (by omega) (by omega))) (by omega)
  have he := card_bijection (fun t:Int=>1≤t ∧ t<lim+1) (RCFiber n m p q)
    (RCRay p q) (fun ab=>ab.1/(p*(p+q)))
    (fun t ht=>(fiber_iff n m p q _ hp hq hg).mpr ⟨t,by dsimp[lim] at ht;exact ⟨by omega,by omega⟩,rfl⟩)
    (fun ab hab=>by
      obtain ⟨t,ht,rfl⟩:=(fiber_iff n m p q ab hp hq hg).mp hab
      dsimp only
      rw[ray_decode p q t hp hq]
      exact ⟨ht.1,by dsimp[lim];omega⟩)
    (fun t _=>ray_decode p q t hp hq)
    (fun ab hab=>by
      obtain ⟨t,ht,rfl⟩:=(fiber_iff n m p q ab hp hq hg).mp hab
      dsimp only
      rw[ray_decode p q t hp hq])
  rw[←he,SumLib.sum_Z_range_const 1 (lim+1) 1 (by omega)]
  change (lim+1-1)*1=lim
  omega
theorem card_union {A : Type} (P Q R : A→Prop) [SumLib.Finite P] [SumLib.Finite Q] [SumLib.Finite R]
    (he : ∀ x,R x ↔ P x ∨ Q x) (hd : ∀ x,P x → Q x → False) :
    SumLib.sum R (fun _=>1)=SumLib.sum P (fun _=>1)+SumLib.sum Q (fun _=>1) := by
  let xs:=SumLib.enum (P:=P)
  let ys:=SumLib.enum (P:=Q)
  let zs:=SumLib.enum (P:=R)
  have hnd : (xs++ys).Nodup := SumLib.NoDup_app_intro xs ys SumLib.enum_nodup SumLib.enum_nodup
    (fun x hx hy=>hd x ((SumLib.enum_ok x).mpr hx) ((SumLib.enum_ok x).mpr hy))
  have hh : ∀ x,x∈zs ↔ x∈xs++ys := by
    intro x
    rw[List.mem_append,←SumLib.enum_ok,←SumLib.enum_ok,←SumLib.enum_ok]
    exact he x
  have h1:=List.Subperm.length_le (List.subperm_of_subset (show zs.Nodup from SumLib.enum_nodup) (fun x hx=>(hh x).mp hx))
  have h2:=List.Subperm.length_le (List.subperm_of_subset hnd (fun x hx=>(hh x).mpr hx))
  change zs.foldr (fun _ (acc:Int)=>1+acc) 0=xs.foldr (fun _ (acc:Int)=>1+acc) 0+ys.foldr (fun _ (acc:Int)=>1+acc) 0
  rw[fold_ones,fold_ones,fold_ones]
  rw[List.length_append] at h1 h2
  omega
theorem progress_step (n m p q ans : Int) (hn : 1≤n) (hm : 1≤m) (hp : 1≤p) (hq : 1≤q)
    (hg : Z.gcd p q=1) (ha : RCProgress n m p q ans) :
    RCProgress n m p (q+1) (ans+min (n/p) (m/q)/(p+q)) := by
  unfold RCProgress at *
  rw[ha,←fiber_card n m p q hn hm hp hq hg]
  symm
  apply card_union
  · intro ab
    unfold RCBefore RCFiber
    constructor
    · rintro ⟨hv,hb⟩
      by_cases ho : ab.1/Z.gcd ab.1 ab.2<p ∨ (ab.1/Z.gcd ab.1 ab.2=p ∧ ab.2/Z.gcd ab.1 ab.2<q)
      · exact Or.inl ⟨hv,ho⟩
      · exact Or.inr ⟨hv,by omega,by omega⟩
    · rintro (⟨hv,hb⟩|⟨hv,hp',hq'⟩) <;> exact ⟨hv,by omega⟩
  · intro ab hp' hq'
    unfold RCBefore at hp'
    obtain ⟨_,hbefore⟩:=hp'
    obtain ⟨_,he,hf⟩:=hq'
    omega
theorem progress_initial (n m : Int) : RCProgress n m 1 1 0 := by
  unfold RCProgress
  symm
  apply card_empty
  rintro ⟨a,b⟩ ⟨⟨⟨ha,hb⟩,hd⟩,hbefore⟩
  obtain ⟨_,hp,hq,_,_,_⟩:=primitive a b ha.1 hb.1
  unfold RCBefore at hbefore
  dsimp only at hbefore
  omega
theorem progress_row (n m p q ans : Int) (hp : 1≤p) (hq : 1≤q) (hm : m≤q*q)
    (h : RCProgress n m p q ans) : RCProgress n m (p+1) 1 ans := by
  unfold RCProgress at *
  rw[h]
  apply card_ext
  intro ab
  have hb : ValidPair n m ab → 1≤ab.2/Z.gcd ab.1 ab.2 ∧ ab.2/Z.gcd ab.1 ab.2<q := by
    rintro ⟨⟨ha,hb⟩,hd⟩
    have hh:=normalized_bounds n m ab.1 ab.2 ⟨ha.1,by omega⟩ ⟨hb.1,by omega⟩ hd
    exact ⟨hh.1.2,by nlinarith [hh.1.2,hh.2.2]⟩
  unfold RCBefore
  constructor <;> rintro ⟨hv,he⟩ <;> have hh:=hb hv <;> exact ⟨hv,by omega⟩
theorem progress_skip (n m p q ans : Int) (hg : Z.gcd p q≠1) (h : RCProgress n m p q ans) :
    RCProgress n m p (q+1) ans := by
  unfold RCProgress at *
  rw[h]
  apply card_ext
  rintro ⟨a,b⟩
  unfold RCBefore
  dsimp only
  constructor
  · rintro ⟨hv,hb⟩;exact ⟨hv,by omega⟩
  · rintro ⟨hv,hb⟩
    have hc:=(primitive a b hv.1.1.1 hv.1.2.1).2.2.2.2.2
    have hne : a/Z.gcd a b≠p ∨ b/Z.gcd a b≠q := by
      by_cases he : a/Z.gcd a b=p
      · right;intro hf;rw[he,hf] at hc;exact hg hc
      · exact Or.inl he
    exact ⟨hv,by omega⟩
theorem progress_finish (n m p ans : Int) (hp : 1≤p) (hn : n≤p*p) (h : RCProgress n m p 1 ans) : Spec n m ans := by
  unfold RCProgress at h
  unfold Spec
  rw[h]
  apply card_ext
  intro ab
  constructor
  · exact And.left
  · rintro hv
    have hh:=normalized_bounds n m ab.1 ab.2 ⟨hv.1.1.1,by have ht:=hv.1.1.2;omega⟩ ⟨hv.1.2.1,by have ht:=hv.1.2.2;omega⟩ hv.2
    exact ⟨hv,Or.inl (by nlinarith [hh.1.1,hh.2.1])⟩
theorem quot_bound (x d e : Int) (hx : 0≤x) (hd : 1≤d) (he : 1≤e) :
    0≤Z.quot (Z.quot x d) e ∧ Z.quot (Z.quot x d) e≤x := by
  have hxdiv : 0≤x/d := Int.ediv_nonneg hx (by omega)
  unfold Z.quot
  rw[Int.tdiv_eq_ediv_of_nonneg hx,Int.tdiv_eq_ediv_of_nonneg hxdiv]
  have h1 : x/d≤x := (Int.ediv_le_iff_le_mul (by omega : 0<d)).mpr (by nlinarith)
  have h2 : (x/d)/e≤x/d := (Int.ediv_le_iff_le_mul (by omega : 0<e)).mpr (by nlinarith)
  exact ⟨Int.ediv_nonneg hxdiv (by omega),by omega⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P078_1967B2_reverse_card_hard_lib
