import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.Nat.Find
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib
open AUXLib SumLib
set_option maxHeartbeats 600000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P
noncomputable def RSum (lo hi:Int) (f:Int → Int):Int:=SumLib.sum (fun i:Int=>lo≤i ∧ i<hi) f
noncomputable def AndExerciseSum (a:List Int):Int:=RSum 0 (Zlength a) (fun l=>
  RSum l (Zlength a) (fun r=>(sublist l (r+1) a).foldl Z.land (-1)))
def ApplyPointUpdate (a:List Int) (u:Int×Int):List Int:=replace_Znth u.1 u.2 a
def Pre (a:List Int) (updates:List (Int×Int)):Prop:=
  (1≤Zlength a ∧ Zlength a≤100000) ∧ (1≤Zlength updates ∧ Zlength updates≤100000) ∧
  Forall (fun x=>0≤x ∧ x≤100000) a ∧
  Forall (fun u=>(0≤u.1 ∧ u.1<Zlength a) ∧ (0≤u.2 ∧ u.2≤100000)) updates
noncomputable def Spec (a:List Int) (updates:List (Int×Int)) (out:List Int):Prop:=∃states:List (List Int),
  Zlength states=Zlength updates+1 ∧ Znth 0 states []=a ∧
  (∀i,0≤i ∧ i<Zlength updates → Znth (i+1) states []=ApplyPointUpdate (Znth i states []) (Znth i updates (0,0))) ∧
  Zlength out=Zlength updates ∧ ∀i,0≤i ∧ i<Zlength out → Znth i out 0=AndExerciseSum (Znth (i+1) states [])
def P073AllOn (b:Int) (xs:List Int):Bool:=xs.all (fun x=>Z.testbit x b)
def P073Indicator (p:Bool):Int:=if p then 1 else 0
noncomputable def P073Prefix (b:Int) (xs:List Int):Int:=
  RSum 1 (Zlength xs+1) (fun k=>P073Indicator (P073AllOn b (sublist 0 k xs)))
noncomputable def P073Suffix (b:Int) (xs:List Int):Int:=
  RSum 1 (Zlength xs+1) (fun k=>P073Indicator (P073AllOn b (sublist (Zlength xs-k) (Zlength xs) xs)))
noncomputable def P073Count (b:Int) (xs:List Int):Int:=
  RSum 0 (Zlength xs) (fun l=>RSum l (Zlength xs) (fun r=>P073Indicator (P073AllOn b (sublist l (r+1) xs))))
noncomputable def P073Summary (b:Int) (xs:List Int) (p s c:Int):Prop:=
  p=P073Prefix b xs ∧ s=P073Suffix b xs ∧ c=P073Count b xs

theorem range_empty (lo hi:Int) (f:Int → Int) (h:hi≤lo):RSum lo hi f=0:=sum_Z_range_empty _ _ _ h
theorem range_cons (lo hi:Int) (f:Int → Int) (h:lo<hi):RSum lo hi f=f lo+RSum (lo+1) hi f:=sum_Z_range_cons _ _ _ h
theorem range_shift (lo hi d:Int) (f:Int → Int):RSum (lo+d) (hi+d) f=RSum lo hi (fun k=>f (k+d)):=sum_Z_range_shift _ _ _ _
theorem range_snoc (lo hi:Int) (f:Int → Int) (h:lo≤hi):RSum lo (hi+1) f=RSum lo hi f+f hi:=sum_Z_range_extend_right _ _ _ h
theorem range_factor (lo hi c:Int) (f:Int → Int):RSum lo hi (fun k=>c*f k)=c*RSum lo hi f:=sum_Z_range_factor_l _ _ _ _
theorem range_ext (lo hi:Int) (f g:Int → Int) (h:∀i,lo≤i ∧ i<hi → f i=g i):RSum lo hi f=RSum lo hi g:=sum_Z_range_ext _ _ _ _ h

theorem all_cons (b x:Int) (xs:List Int):P073AllOn b (x::xs)=(Z.testbit x b && P073AllOn b xs):=rfl
theorem all_app (b:Int) (xs ys:List Int):P073AllOn b (xs++ys)=(P073AllOn b xs && P073AllOn b ys):=List.all_append
theorem indicator_and (p q:Bool):P073Indicator (p&&q)=P073Indicator p*P073Indicator q:=by cases p <;> cases q <;> rfl

theorem prefix_nil (b:Int):P073Prefix b []=0:=range_empty _ _ _ (by change (0:Int)+1≤1;omega)
theorem suffix_nil (b:Int):P073Suffix b []=0:=range_empty _ _ _ (by change (0:Int)+1≤1;omega)
theorem count_nil (b:Int):P073Count b []=0:=range_empty _ _ _ (by change (0:Int)≤0;omega)

theorem prefix_cons (b x:Int) (xs:List Int):
    P073Prefix b (x::xs)=P073Indicator (Z.testbit x b)*(1+P073Prefix b xs):=by
  unfold P073Prefix
  rw[Zlength_cons]
  have hs:=range_shift 0 (Zlength xs+1) 1 (fun k=>P073Indicator (P073AllOn b (sublist 0 k (x::xs))))
  rw[Int.zero_add] at hs
  rw[hs,range_cons 0 (Zlength xs+1) _ (by have:=Zlength_nonneg xs;omega)]
  have hhead:P073Indicator (P073AllOn b (sublist 0 (0+1) (x::xs)))=P073Indicator (Z.testbit x b):=by
    change P073Indicator (Z.testbit x b && true)=P073Indicator (Z.testbit x b)
    rw[Bool.and_true]
  rw[hhead]
  have he:RSum (0+1) (Zlength xs+1) (fun k=>P073Indicator (P073AllOn b (sublist 0 (k+1) (x::xs))))=
      RSum 1 (Zlength xs+1) (fun k=>P073Indicator (Z.testbit x b)*P073Indicator (P073AllOn b (sublist 0 k xs))):=by
    apply range_ext
    intro k hk
    rw[sublist_cons1 (k+1) x xs (by omega),Int.add_sub_cancel,all_cons,indicator_and]
  rw[he,range_factor]
  ring

theorem suffix_cons (b x:Int) (xs:List Int):
    P073Suffix b (x::xs)=P073Suffix b xs+P073Indicator (P073AllOn b (x::xs)):=by
  unfold P073Suffix
  rw[Zlength_cons,range_snoc 1 (Zlength xs+1) _ (by have:=Zlength_nonneg xs;omega)]
  have hz:Zlength xs+1-(Zlength xs+1)=0:=by omega
  rw[hz,sublist_self (x::xs) (Zlength xs+1) (by rw[Zlength_cons])]
  congr 1
  apply range_ext
  intro k hk
  rw[sublist_cons2 (Zlength xs+1-k) (Zlength xs+1) x xs (by omega) (by rw[Zlength_cons])]
  rw[show Zlength xs+1-k-1=Zlength xs-k by omega,Int.add_sub_cancel]

theorem count_cons (b x:Int) (xs:List Int):
    P073Count b (x::xs)=P073Count b xs+P073Prefix b (x::xs):=by
  unfold P073Count
  rw[Zlength_cons,range_cons 0 (Zlength xs+1) _ (by have:=Zlength_nonneg xs;omega)]
  have hp:RSum 0 (Zlength xs+1) (fun r=>P073Indicator (P073AllOn b (sublist 0 (r+1) (x::xs))))=P073Prefix b (x::xs):=by
    unfold P073Prefix
    rw[Zlength_cons]
    exact (range_shift 0 (Zlength xs+1) 1 (fun k=>P073Indicator (P073AllOn b (sublist 0 k (x::xs))))).symm
  rw[hp]
  have hc:RSum (0+1) (Zlength xs+1) (fun l=>RSum l (Zlength xs+1) (fun r=>P073Indicator (P073AllOn b (sublist l (r+1) (x::xs)))))=
      RSum 0 (Zlength xs) (fun l=>RSum l (Zlength xs) (fun r=>P073Indicator (P073AllOn b (sublist l (r+1) xs)))):=by
    rw[range_shift]
    apply range_ext
    intro l hl
    rw[range_shift]
    apply range_ext
    intro r hr
    rw[sublist_cons2 (l+1) (r+1+1) x xs (by omega) (by rw[Zlength_cons];omega)]
    simp only[Int.add_sub_cancel]
  rw[hc]
  ring

theorem prefix_bounds (b:Int) (xs:List Int):
    (0≤P073Prefix b xs ∧ P073Prefix b xs≤Zlength xs) ∧ (P073Prefix b xs=Zlength xs ↔ P073AllOn b xs=true):=by
  induction xs with
  | nil=>rw[prefix_nil];change (0≤0 ∧ 0≤0) ∧ (0=0 ↔ true=true);decide
  | cons x xs ih=>
    rw[prefix_cons,Zlength_cons,all_cons]
    have hlen:=Zlength_nonneg xs
    cases hb:Z.testbit x b
    · simp only[P073Indicator,Bool.false_and,Bool.false_eq_true,if_false,Int.zero_mul]
      refine ⟨⟨by omega,by omega⟩,⟨?_,?_⟩⟩
      · intro h;omega
      · intro h;cases h
    · simp only[P073Indicator,hb,Bool.true_and,if_true,Int.one_mul]
      constructor
      · omega
      · constructor
        · intro h;exact ih.2.mp (by omega)
        · intro h;have:=ih.2.mpr h;omega

theorem suffix_bounds (b:Int) (xs:List Int):
    (0≤P073Suffix b xs ∧ P073Suffix b xs≤Zlength xs) ∧ (P073Suffix b xs=Zlength xs ↔ P073AllOn b xs=true):=by
  induction xs with
  | nil=>rw[suffix_nil];change (0≤0 ∧ 0≤0) ∧ (0=0 ↔ true=true);decide
  | cons x xs ih=>
    have hlen:=Zlength_nonneg xs
    cases ha:P073AllOn b (x::xs)
    · rw[suffix_cons,Zlength_cons,ha]
      change (0≤P073Suffix b xs+0 ∧ P073Suffix b xs+0≤Zlength xs+1) ∧
        (P073Suffix b xs+0=Zlength xs+1 ↔ false=true)
      refine ⟨⟨by omega,by omega⟩,⟨?_,?_⟩⟩
      · intro h;omega
      · intro h;cases h
    · have ht:P073AllOn b xs=true:=by
        have hh:=ha
        rw[all_cons,Bool.and_eq_true] at hh
        exact hh.2
      have hf:=ih.2.mpr ht
      rw[suffix_cons,Zlength_cons,ha,hf]
      change (0≤Zlength xs+1 ∧ Zlength xs+1≤Zlength xs+1) ∧
        (Zlength xs+1=Zlength xs+1 ↔ true=true)
      exact ⟨⟨by omega,by omega⟩,⟨fun _=>rfl,fun _=>rfl⟩⟩

theorem prefix_app (b:Int) (xs ys:List Int):
    P073Prefix b (xs++ys)=P073Prefix b xs+P073Indicator (P073AllOn b xs)*P073Prefix b ys:=by
  induction xs with
  | nil=>rw[List.nil_append,prefix_nil];change P073Prefix b ys=0+1*P073Prefix b ys;ring
  | cons x xs ih=>rw[List.cons_append,prefix_cons,prefix_cons,ih,all_cons,indicator_and];ring

theorem suffix_app (b:Int) (xs ys:List Int):
    P073Suffix b (xs++ys)=P073Suffix b ys+P073Indicator (P073AllOn b ys)*P073Suffix b xs:=by
  induction xs with
  | nil=>rw[List.nil_append,suffix_nil];ring
  | cons x xs ih=>
    rw[List.cons_append,suffix_cons,suffix_cons,ih]
    have he:P073AllOn b (x::(xs++ys))=(P073AllOn b (x::xs)&&P073AllOn b ys):=all_app b (x::xs) ys
    rw[he,indicator_and];ring

theorem count_app (b:Int) (xs ys:List Int):
    P073Count b (xs++ys)=P073Count b xs+P073Count b ys+P073Suffix b xs*P073Prefix b ys:=by
  induction xs with
  | nil=>rw[List.nil_append,count_nil,suffix_nil];ring
  | cons x xs ih=>
    rw[List.cons_append,count_cons,count_cons,ih,suffix_cons]
    have he:P073Prefix b (x::(xs++ys))=P073Prefix b (x::xs)+P073Indicator (P073AllOn b (x::xs))*P073Prefix b ys:=prefix_app b (x::xs) ys
    rw[he];ring

theorem count_bounds (b:Int) (xs:List Int):0≤P073Count b xs ∧
    2*P073Count b xs≤Zlength xs*(Zlength xs+1) ∧ P073Prefix b xs≤P073Count b xs ∧ P073Suffix b xs≤P073Count b xs:=by
  induction xs with
  | nil=>rw[count_nil,prefix_nil,suffix_nil];change 0≤0 ∧ 2*0≤0*(0+1) ∧ 0≤0 ∧ 0≤0;decide
  | cons x xs ih=>
    obtain ⟨hp,hfull⟩:=prefix_bounds b (x::xs)
    have hl:=Zlength_nonneg xs
    rw[count_cons,Zlength_cons,suffix_cons]
    rw[Zlength_cons] at hp hfull
    cases hb:P073AllOn b (x::xs)
    · simp only[hb,P073Indicator,Bool.false_eq_true,if_false,if_true];constructor;· nlinarith
      constructor;· nlinarith
      constructor <;> nlinarith
    · have hf:=hfull.mpr hb
      simp only[hb,P073Indicator,Bool.false_eq_true,if_false,if_true]
      constructor;· nlinarith
      constructor;· nlinarith
      constructor <;> nlinarith

inductive P073Desc:Int → Int → Int → Int → Int → Int → Prop
  | here (v l r):P073Desc v l r v l r
  | left {v l r w lo hi}:r-l>1 → P073Desc (2*v) l ((l+r)/2) w lo hi → P073Desc v l r w lo hi
  | right {v l r w lo hi}:r-l>1 → P073Desc (2*v+1) ((l+r)/2) r w lo hi → P073Desc v l r w lo hi

def P073Layout (n v l r:Int):Prop:=∀w lo hi,P073Desc v l r w lo hi →
  (0<w ∧ w<4*n) ∧ (0≤lo ∧ lo<hi) ∧ hi≤n
noncomputable def P073Tree (n v l r:Int) (xs pr su ct ln:List Int):Prop:=∀w lo hi,P073Desc v l r w lo hi →
  Znth w ln 0=hi-lo ∧ ∀b,0≤b ∧ b<17 → P073Summary b (sublist lo hi xs)
    (Znth (b*4*n+w) pr 0) (Znth (b*4*n+w) su 0) (Znth (b*4*n+w) ct 0)
def P073ZeroTree (n v l r:Int) (pr su ct ln:List Int):Prop:=∀w lo hi,P073Desc v l r w lo hi →
  Znth w ln 0=0 ∧ ∀b,0≤b ∧ b<17 → Znth (b*4*n+w) pr 0=0 ∧ Znth (b*4*n+w) su 0=0 ∧ Znth (b*4*n+w) ct 0=0
def P073OutsideTree (n v l r:Int) (oldpr oldsu oldct oldln pr su ct ln:List Int):Prop:=
  (∀w,0≤w ∧ w<4*n → (∀lo hi,¬P073Desc v l r w lo hi) → Znth w ln 0=Znth w oldln 0) ∧
  (∀w b,0≤w ∧ w<4*n → 0≤b ∧ b<17 → (∀lo hi,¬P073Desc v l r w lo hi) →
    Znth (b*4*n+w) pr 0=Znth (b*4*n+w) oldpr 0 ∧
    Znth (b*4*n+w) su 0=Znth (b*4*n+w) oldsu 0 ∧ Znth (b*4*n+w) ct 0=Znth (b*4*n+w) oldct 0)
noncomputable def P073NodePrefix (n v bits:Int) (xs pr su ct:List Int):Prop:=∀b,0≤b ∧ b<bits →
  P073Summary b xs (Znth (b*4*n+v) pr 0) (Znth (b*4*n+v) su 0) (Znth (b*4*n+v) ct 0)
def P073NodeFrame (n v bits:Int) (oldpr oldsu oldct pr su ct:List Int):Prop:=∀b w,
  0≤b ∧ b<17 → 0≤w ∧ w<4*n → (w≠v ∨ bits≤b) →
  Znth (b*4*n+w) pr 0=Znth (b*4*n+w) oldpr 0 ∧
  Znth (b*4*n+w) su 0=Znth (b*4*n+w) oldsu 0 ∧ Znth (b*4*n+w) ct 0=Znth (b*4*n+w) oldct 0
def P073BufferBounds (n:Int) (pr su ct ln:List Int):Prop:=
  (∀k,0≤k ∧ k<68*n → (0≤Znth k pr 0 ∧ Znth k pr 0≤n) ∧ (0≤Znth k su 0 ∧ Znth k su 0≤n) ∧
    (0≤Znth k ct 0 ∧ Znth k ct 0≤n*(n+1)/2)) ∧
  (∀k,0≤k ∧ k<4*n → 0≤Znth k ln 0 ∧ Znth k ln 0≤n)
noncomputable def P073Weighted (xs:List Int) (bits:Int):Int:=RSum 0 bits (fun b=>P073Count b xs*Z.pow 2 b)
noncomputable def P073History (initial:List Int) (updates:List (Int×Int)) (done:Int) (current output:List Int):Prop:=
  ∃states:List (List Int),Zlength states=done+1 ∧ Znth 0 states []=initial ∧ Znth done states []=current ∧
  (∀i,0≤i ∧ i<done → Znth (i+1) states []=ApplyPointUpdate (Znth i states []) (Znth i updates (0,0))) ∧
  Zlength output=done ∧ ∀i,0≤i ∧ i<done → Znth i output 0=AndExerciseSum (Znth (i+1) states [])

theorem desc_mono {v l r w lo hi:Int} (hd:P073Desc v l r w lo hi) (hv:0<v):v≤w:=by
  induction hd with
  | here=>omega
  | left h hd ih=>have hh:=ih (by omega);omega
  | right h hd ih=>have hh:=ih (by omega);omega

theorem desc_cone {v l r w lo hi:Int} (hd:P073Desc v l r w lo hi):
    ∃d:Nat,v*(2:Int)^d≤w ∧ w<(v+1)*(2:Int)^d:=by
  induction hd with
  | here v l r=>exact ⟨0,by norm_num,by norm_num⟩
  | @left v l r w lo hi h hd ih=>
    obtain ⟨d,hl,hu⟩:=ih
    have hp:0<(2:Int)^d:=Int.pow_pos (by omega)
    refine ⟨d+1,?_,?_⟩ <;> rw[_root_.pow_succ] <;> nlinarith
  | @right v l r w lo hi h hd ih=>
    obtain ⟨d,hl,hu⟩:=ih
    have hp:0<(2:Int)^d:=Int.pow_pos (by omega)
    refine ⟨d+1,?_,?_⟩ <;> rw[_root_.pow_succ] <;> nlinarith

theorem desc_siblings (v l m r w lo hi lo' hi':Int) (hv:0<v)
    (hl:P073Desc (2*v) l m w lo hi) (hr:P073Desc (2*v+1) m r w lo' hi'):False:=by
  obtain ⟨d,hdl,hdu⟩:=desc_cone hl
  obtain ⟨e,hel,heu⟩:=desc_cone hr
  have hdp:0<(2:Int)^d:=Int.pow_pos (by omega)
  have hep:0<(2:Int)^e:=Int.pow_pos (by omega)
  rcases lt_trichotomy d e with hlt|heq|hgt
  · have hp:(2:Int)^(d+1)≤(2:Int)^e:=_root_.pow_le_pow_right₀ (by omega) (by omega)
    rw[_root_.pow_succ] at hp
    nlinarith
  · subst e;nlinarith
  · have hp:(2:Int)^(e+1)≤(2:Int)^d:=_root_.pow_le_pow_right₀ (by omega) (by omega)
    rw[_root_.pow_succ] at hp
    nlinarith

theorem mid_bounds (l r:Int) (hlr:r-l>1):l<(l+r)/2 ∧ (l+r)/2<r:=by omega

theorem desc_domains {v l r w lo hi:Int} (hd:P073Desc v l r w lo hi) (hlr:l<r):
    l≤lo ∧ lo<hi ∧ hi≤r:=by
  induction hd with
  | here=>omega
  | @left v l r w lo hi h hd ih=>have hm:=mid_bounds l r h;have hh:=ih hm.1;omega
  | @right v l r w lo hi h hd ih=>have hm:=mid_bounds l r h;have hh:=ih hm.2;omega

theorem children_layout (n v l r:Int) (hr:r-l>1) (hl:P073Layout n v l r):
    P073Layout n (2*v) l ((l+r)/2) ∧ P073Layout n (2*v+1) ((l+r)/2) r:=by
  exact ⟨fun w lo hi hd=>hl w lo hi (.left hr hd),fun w lo hi hd=>hl w lo hi (.right hr hd)⟩

theorem desc_power_bound (k:Nat) (v l r w lo hi:Int) (hv:0<v) (hlr:0≤l ∧ l<r)
    (hlen:r-l≤(2:Int)^k) (hd:P073Desc v l r w lo hi):
    (0<w ∧ w<(v+1)*(2:Int)^k) ∧ (l≤lo ∧ lo<hi) ∧ hi≤r:=by
  induction k generalizing v l r w lo hi with
  | zero=>
    norm_num only[_root_.pow_zero] at hlen ⊢
    cases hd with
    | here=>constructor;· constructor <;> omega
            constructor;· constructor <;> omega
            omega
    | left h _=>omega
    | right h _=>omega
  | succ k ih=>
    rw[_root_.pow_succ] at hlen ⊢
    have hp:0<(2:Int)^k:=Int.pow_pos (by omega)
    cases hd with
    | here=>refine ⟨⟨hv,?_⟩,⟨by omega,hlr.2⟩,by omega⟩;nlinarith
    | left h hd=>
      have hm:=mid_bounds l r h
      have hchild:((l+r)/2)-l≤(2:Int)^k:=by omega
      obtain ⟨hw,hlo,hhi⟩:=ih (2*v) l ((l+r)/2) w lo hi (by omega) ⟨hlr.1,hm.1⟩ hchild hd
      refine ⟨⟨hw.1,?_⟩,hlo,by omega⟩;nlinarith
    | right h hd=>
      have hm:=mid_bounds l r h
      have hchild:r-((l+r)/2)≤(2:Int)^k:=by omega
      obtain ⟨hw,hlo,hhi⟩:=ih (2*v+1) ((l+r)/2) r w lo hi (by omega) ⟨by omega,hm.2⟩ hchild hd
      refine ⟨⟨hw.1,?_⟩,⟨by omega,hlo.2⟩,hhi⟩;nlinarith

theorem next_power (n:Int) (hn:1≤n):∃k:Nat,n≤(2:Int)^k ∧ (2:Int)^k<2*n:=by
  have hex:∃k:Nat,n≤(2:Int)^k:=by
    refine ⟨n.toNat,?_⟩
    have hh:(n.toNat:Int)<((2^n.toNat:Nat):Int):=by exact_mod_cast (Nat.lt_two_pow_self (n:=n.toNat))
    rw[Int.toNat_of_nonneg (by omega)] at hh
    norm_cast at hh ⊢
    omega
  let k:=Nat.find hex
  have hk:n≤(2:Int)^k:=Nat.find_spec hex
  refine ⟨k,hk,?_⟩
  cases he:k with
  | zero=>norm_num only[_root_.pow_zero];omega
  | succ j=>
    have hmin:¬n≤(2:Int)^j:=Nat.find_min hex (by change j<k;omega)
    rw[_root_.pow_succ];omega

theorem root_layout (n:Int) (hn:1≤n):P073Layout n 1 0 n:=by
  obtain ⟨k,hk,hsmall⟩:=next_power n hn
  intro w lo hi hd
  obtain ⟨hw,hlo,hhi⟩:=desc_power_bound k 1 0 n w lo hi (by omega) (by omega) (by omega) hd
  exact ⟨⟨hw.1,by nlinarith⟩,⟨hlo.1,hlo.2⟩,hhi⟩

theorem summary_singleton (b x:Int):P073Summary b [x]
    (P073Indicator (Z.testbit x b)) (P073Indicator (Z.testbit x b)) (P073Indicator (Z.testbit x b)):=by
  unfold P073Summary
  rw[count_cons,prefix_cons,suffix_cons,prefix_nil,suffix_nil,count_nil]
  change _ ∧ _ ∧ _
  have he:P073AllOn b [x]=Z.testbit x b:=by change (Z.testbit x b && true)=_;rw[Bool.and_true]
  rw[he]
  constructor;· ring
  constructor <;> ring

theorem summary_app (b:Int) (xs ys:List Int) (pl sl cl pr sr cr p s:Int)
    (hl:P073Summary b xs pl sl cl) (hr:P073Summary b ys pr sr cr)
    (hp:(pl=Zlength xs ∧ p=pl+pr) ∨ (pl≠Zlength xs ∧ p=pl))
    (hs:(sr=Zlength ys ∧ s=sr+sl) ∨ (sr≠Zlength ys ∧ s=sr)):
    P073Summary b (xs++ys) p s (cl+cr+sl*pr):=by
  obtain ⟨rfl,rfl,rfl⟩:=hl
  obtain ⟨rfl,rfl,rfl⟩:=hr
  unfold P073Summary
  rw[prefix_app,suffix_app,count_app]
  refine ⟨?_,?_,rfl⟩
  · have hfull:=(prefix_bounds b xs).2
    rcases hp with ⟨h,hp⟩|⟨h,hp⟩
    · have ht:=hfull.mp h
      rw[ht]
      change p=P073Prefix b xs+1*P073Prefix b ys
      nlinarith
    · have ht:P073AllOn b xs=false:=by
        cases he:P073AllOn b xs
        · rfl
        · exact False.elim (h (hfull.mpr he))
      rw[ht]
      change p=P073Prefix b xs+0*P073Prefix b ys
      nlinarith
  · have hfull:=(suffix_bounds b ys).2
    rcases hs with ⟨h,hs⟩|⟨h,hs⟩
    · have ht:=hfull.mp h
      rw[ht]
      change s=P073Suffix b ys+1*P073Suffix b xs
      nlinarith
    · have ht:P073AllOn b ys=false:=by
        cases he:P073AllOn b ys
        · rfl
        · exact False.elim (h (hfull.mpr he))
      rw[ht]
      change s=P073Suffix b ys+0*P073Suffix b xs
      nlinarith

theorem packed_injective (n b d v w:Int) (hv:0≤v ∧ v<4*n) (hw:0≤w ∧ w<4*n)
    (he:b*4*n+v=d*4*n+w):b=d ∧ v=w:=by
  have hn:0<n:=by omega
  have hbd:b=d:=by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h <;> nlinarith
  constructor
  · exact hbd
  · rw[hbd] at he;omega

theorem weighted_step (xs:List Int) (b:Int) (hb:0≤b):
    P073Weighted xs (b+1)=P073Weighted xs b+P073Count b xs*Z.pow 2 b:=range_snoc 0 b _ hb

theorem history_finish (a current output:List Int) (updates:List (Int×Int))
    (hh:P073History a updates (Zlength updates) current output):Spec a updates output:=by
  obtain ⟨st,hl,hfirst,hcur,hsteps,hlen,hout⟩:=hh
  exact ⟨st,hl,hfirst,hsteps,hlen,by intro i hi;exact hout i (by omega)⟩

theorem bit_indicator (x k:Nat):P073Indicator (Z.testbit x k)=((x/2^k%2:Nat):Int):=by
  change P073Indicator (Nat.testBit x k)=_
  rw[Nat.testBit_eq_decide_div_mod_eq]
  by_cases h:x/2^k%2=1
  · simp only[h,decide_true,P073Indicator,if_true];rfl
  · have hz:x/2^k%2=0:=by omega
    have hd:decide (x/2^k%2=1)=false:=decide_eq_false h
    rw[hd]
    change (0:Int)=((x/2^k%2:Nat):Int)
    omega

theorem bits_mod (x k:Nat):RSum 0 k (fun b=>P073Indicator (Z.testbit x b)*Z.pow 2 b)=((x%2^k:Nat):Int):=by
  induction k with
  | zero=>rw[range_empty _ _ _ (by omega)];simp only[_root_.pow_zero,Nat.mod_one,Nat.cast_zero]
  | succ k ih=>
    change RSum 0 ((k:Int)+1) _=_
    rw[range_snoc _ _ _ (by omega),ih,bit_indicator]
    change ((x%2^k:Nat):Int)+((x/2^k%2:Nat):Int)*(2:Int)^k=((x%2^(k+1):Nat):Int)
    rw[_root_.pow_succ,Nat.mod_mul]
    push_cast
    ring

theorem finite_bits (z:Int) (hz:0≤z ∧ z<131072):
    z=RSum 0 17 (fun b=>P073Indicator (Z.testbit z b)*Z.pow 2 b):=by
  obtain ⟨x,rfl⟩:=Int.eq_ofNat_of_zero_le hz.1
  have hh:=bits_mod x 17
  change RSum 0 17 (fun b=>P073Indicator (Z.testbit x b)*Z.pow 2 b)=((x%2^17:Nat):Int) at hh
  rw[hh]
  have hx:x<2^17:=by norm_num;omega
  rw[Nat.mod_eq_of_lt hx]

theorem fold_bits (b:Int) (xs:List Int) (acc:Int):
    Z.testbit (xs.foldl Z.land acc) b=(Z.testbit acc b && P073AllOn b xs):=by
  induction xs generalizing acc with
  | nil=>change Z.testbit acc b=(Z.testbit acc b && true);rw[Bool.and_true]
  | cons x xs ih=>rw[List.foldl_cons,ih,Z.land_spec,all_cons,Bool.and_assoc]

theorem fold_mone_bits (b:Int) (xs:List Int) (hb:0≤b):
    Z.testbit (xs.foldl Z.land (-1)) b=P073AllOn b xs:=by
  rw[fold_bits]
  obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb
  have hh:Z.testbit (-1) (b:Int)=true:=by change Bool.not (Nat.testBit 0 b)=true;rw[Nat.zero_testBit];rfl
  rw[hh,Bool.true_and]

theorem land_nonneg_bound (x y:Int) (hx:0≤x) (hy:0≤y):0≤Z.land x y ∧ Z.land x y≤x:=by
  obtain ⟨x,rfl⟩:=Int.eq_ofNat_of_zero_le hx
  obtain ⟨y,rfl⟩:=Int.eq_ofNat_of_zero_le hy
  change 0≤((x &&& y:Nat):Int) ∧ ((x &&& y:Nat):Int)≤(x:Int)
  exact ⟨by omega,by exact_mod_cast (Nat.and_le_left (n:=x) (m:=y))⟩

theorem land_mone (x:Int) (hx:0≤x):Z.land (-1) x=x:=by
  obtain ⟨x,rfl⟩:=Int.eq_ofNat_of_zero_le hx
  change ((Nat.xor x (Nat.land 0 x)):Int)=(x:Int)
  have hland:Nat.land 0 x=0:=Nat.zero_and x
  have hxor:Nat.xor x 0=x:=Nat.xor_zero x
  rw[hland,hxor]

theorem fold_bound (xs:List Int) (acc:Int) (ha:0≤acc ∧ acc<131072) (hx:∀x∈xs,0≤x):
    0≤xs.foldl Z.land acc ∧ xs.foldl Z.land acc<131072:=by
  induction xs generalizing acc with
  | nil=>exact ha
  | cons x xs ih=>
    have hb:=land_nonneg_bound acc x ha.1 (hx x List.mem_cons_self)
    exact ih _ (by omega) (by intro y hy;exact hx y (List.mem_cons_of_mem _ hy))

theorem nonempty_fold_bound (xs:List Int) (hne:xs≠[]) (hx:∀x∈xs,0≤x ∧ x≤100000):
    0≤xs.foldl Z.land (-1) ∧ xs.foldl Z.land (-1)<131072:=by
  cases xs with
  | nil=>exact False.elim (hne rfl)
  | cons x xs=>
    have hh:=hx x List.mem_cons_self
    rw[List.foldl_cons,land_mone x hh.1]
    exact fold_bound xs x (by omega) (by intro y hy;exact (hx y (List.mem_cons_of_mem _ hy)).1)

theorem range_as_sum (lo hi:Int) (f:Int → Int):RSum lo hi f=((Zrange lo hi).map f).sum:=by
  rw[RSum,sum_range_unfold]
  generalize Zrange lo hi=xs
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only[List.foldr_cons,List.map_cons,List.sum_cons,ih]

theorem sum_map_add {A:Type} (xs:List A) (f g:A → Int):
    (xs.map (fun x=>f x+g x)).sum=(xs.map f).sum+(xs.map g).sum:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp only[List.map_cons,List.sum_cons,ih];ring

theorem sum_swap {A B:Type} (xs:List A) (ys:List B) (f:A → B → Int):
    (xs.map (fun x=>(ys.map (f x)).sum)).sum=(ys.map (fun y=>(xs.map (fun x=>f x y)).sum)).sum:=by
  induction xs with
  | nil=>simp only[List.map_nil,List.sum_nil,List.map_const',List.sum_replicate,nsmul_zero]
  | cons x xs ih=>simp only[List.map_cons,List.sum_cons];rw[sum_map_add,ih]

theorem range_swap (a b c d:Int) (f:Int → Int → Int):
    RSum a b (fun x=>RSum c d (f x))=RSum c d (fun y=>RSum a b (fun x=>f x y)):=by
  simp only[range_as_sum]
  exact sum_swap _ _ _

theorem range_factor_right (lo hi c:Int) (f:Int → Int):RSum lo hi (fun k=>f k*c)=RSum lo hi f*c:=sum_Z_range_factor_r _ _ _ _

theorem interval_bound (xs:List Int) (l r:Int) (hl:0≤l ∧ l≤r) (hr:r<Zlength xs)
    (hx:Forall (fun x=>0≤x ∧ x≤100000) xs):
    0≤(sublist l (r+1) xs).foldl Z.land (-1) ∧ (sublist l (r+1) xs).foldl Z.land (-1)<131072:=by
  have hlen:=sublist_length l (r+1) xs (by omega) (by omega)
  have hne:sublist l (r+1) xs≠[]:=by
    intro he;rw[he,List.length_nil] at hlen;omega
  apply nonempty_fold_bound _ hne
  intro x he
  exact hx.mem (List.mem_of_mem_take (List.mem_of_mem_drop he))

theorem weighted_spec (xs:List Int) (hx:Forall (fun x=>0≤x ∧ x≤100000) xs):
    P073Weighted xs 17=AndExerciseSum xs:=by
  unfold P073Weighted P073Count AndExerciseSum
  have hscale:RSum 0 17 (fun b=>(RSum 0 (Zlength xs) (fun l=>RSum l (Zlength xs)
        (fun r=>P073Indicator (P073AllOn b (sublist l (r+1) xs)))))*Z.pow 2 b)=
      RSum 0 17 (fun b=>RSum 0 (Zlength xs) (fun l=>RSum l (Zlength xs)
        (fun r=>P073Indicator (P073AllOn b (sublist l (r+1) xs))*Z.pow 2 b))):=by
    apply range_ext
    intro b hb
    rw[←range_factor_right]
    apply range_ext
    intro l hl
    exact (range_factor_right _ _ _ _).symm
  rw[hscale,range_swap 0 17 0 (Zlength xs)]
  apply range_ext
  intro l hl
  rw[range_swap 0 17 l (Zlength xs)]
  apply range_ext
  intro r hr
  have hb:=interval_bound xs l r (by omega) hr.2 hx
  rw[finite_bits _ hb]
  apply range_ext
  intro b hb
  rw[fold_mone_bits b _ hb.1]

theorem member_index (xs:List Int) (x:Int) (hx:x∈xs):∃i:Int,0≤i ∧ i<Zlength xs ∧ Znth i xs 0=x:=by
  obtain ⟨i,hi,hx⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,by change (i:Int)<(xs.length:Int);omega,?_⟩
  change xs.getD i 0=x
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact hx

theorem weighted_spec_indexed (xs:List Int)
    (hx:∀i,0≤i ∧ i<Zlength xs → 0≤Znth i xs 0 ∧ Znth i xs 0≤100000):P073Weighted xs 17=AndExerciseSum xs:=by
  apply weighted_spec
  apply Forall.iff_forall_mem.mpr
  intro x he
  obtain ⟨i,hi,hil,hread⟩:=member_index xs x he
  rw[←hread];exact hx i ⟨hi,hil⟩

theorem getD_replace_other {A:Type} (xs:List A) (i j:Nat) (value d:A) (h:i≠j):
    (replace_nth i xs value).getD j d=xs.getD j d:=by
  induction xs generalizing i j with
  | nil=>cases i <;> rfl
  | cons a xs ih=>
    cases i with
    | zero=>cases j with
      | zero=>exact False.elim (h rfl)
      | succ j=>rfl
    | succ i=>cases j with
      | zero=>rfl
      | succ j=>exact ih i j (by omega)

theorem read_replace_other (xs:List Int) (i j value:Int) (hi:0≤i) (hj:0≤j) (hne:i≠j):
    Znth j (replace_Znth i value xs) 0=Znth j xs 0:=
  getD_replace_other xs i.toNat j.toNat value 0 (by omega)

theorem replace_bound (xs:List Int) (i k value cap:Int) (hi:0≤i) (hk:0≤k)
    (hv:0≤value ∧ value≤cap) (hx:0≤Znth k xs 0 ∧ Znth k xs 0≤cap):
    0≤Znth k (replace_Znth i value xs) 0 ∧ Znth k (replace_Znth i value xs) 0≤cap:=by
  by_cases he:i=k
  · subst k
    by_cases hb:i<Zlength xs
    · rw[Znth_replace_Znth_Same 0 xs i value ⟨hi,hb⟩];exact hv
    · rw[replace_Znth_nothing i xs value (by omega)];exact hx
  · rw[read_replace_other xs i k value hi hk he];exact hx

theorem buffer_write (n i b p s c:Int) (xs pr su ct ln:List Int)
    (hi:0≤i) (hn:0≤n) (hl:Zlength xs≤n) (hb:P073BufferBounds n pr su ct ln)
    (hs:P073Summary b xs p s c):
    P073BufferBounds n (replace_Znth i p pr) (replace_Znth i s su) (replace_Znth i c ct) ln:=by
  obtain ⟨hp,hss,hc⟩:=hs
  have hpb:=(prefix_bounds b xs).1
  have hsb:=(suffix_bounds b xs).1
  have hcb:=count_bounds b xs
  have hl0:=Zlength_nonneg xs
  have hp':0≤p ∧ p≤n:=by omega
  have hs':0≤s ∧ s≤n:=by omega
  have hc':0≤c ∧ c≤n*(n+1)/2:=by
    constructor
    · omega
    · have hsq:Zlength xs*(Zlength xs+1)≤n*(n+1):=by nlinarith
      omega
  refine ⟨?_,hb.2⟩
  intro k hk
  obtain ⟨hpr,hsu,hct⟩:=hb.1 k hk
  exact ⟨replace_bound pr i k p n hi hk.1 hp' hpr,
    replace_bound su i k s n hi hk.1 hs' hsu,replace_bound ct i k c (n*(n+1)/2) hi hk.1 hc' hct⟩

theorem node_write (n v b p s c:Int) (xs pr su ct:List Int)
    (hv:0≤v ∧ v<4*n) (hb:0≤b ∧ b<17)
    (hl:Zlength pr=68*n ∧ Zlength su=68*n ∧ Zlength ct=68*n)
    (hold:P073NodePrefix n v b xs pr su ct) (hnew:P073Summary b xs p s c):
    P073NodePrefix n v (b+1) xs (replace_Znth (b*4*n+v) p pr)
      (replace_Znth (b*4*n+v) s su) (replace_Znth (b*4*n+v) c ct):=by
  have hn:0<n:=by omega
  have hi:0≤b*4*n+v ∧ b*4*n+v<68*n:=by constructor <;> nlinarith
  intro d hd
  by_cases he:d=b
  · subst d
    unfold P073Summary
    rw[Znth_replace_Znth_Same 0 pr _ p (by omega),Znth_replace_Znth_Same 0 su _ s (by omega),Znth_replace_Znth_Same 0 ct _ c (by omega)]
    exact hnew
  · have hne:b*4*n+v≠d*4*n+v:=by intro h;have:=packed_injective n b d v v hv hv h;omega
    unfold P073Summary
    rw[read_replace_other pr _ _ p hi.1 (by nlinarith) hne,
      read_replace_other su _ _ s hi.1 (by nlinarith) hne,read_replace_other ct _ _ c hi.1 (by nlinarith) hne]
    exact hold d (by omega)

theorem frame_write (n v b p s c:Int) (opr osu oct pr su ct:List Int)
    (hv:0≤v ∧ v<4*n) (hb:0≤b)
    (hf:P073NodeFrame n v b opr osu oct pr su ct):
    P073NodeFrame n v (b+1) opr osu oct (replace_Znth (b*4*n+v) p pr)
      (replace_Znth (b*4*n+v) s su) (replace_Znth (b*4*n+v) c ct):=by
  have hn:0<n:=by omega
  intro d w hd hw hout
  have hne:b*4*n+v≠d*4*n+w:=by intro h;have:=packed_injective n b d v w hv hw h;omega
  rw[read_replace_other pr _ _ p (by nlinarith) (by nlinarith) hne,
    read_replace_other su _ _ s (by nlinarith) (by nlinarith) hne,
    read_replace_other ct _ _ c (by nlinarith) (by nlinarith) hne]
  exact hf d w hd hw (by omega)

theorem node_preserve (n v w b bits p s c:Int) (xs pr su ct:List Int)
    (hv:0≤v ∧ v<4*n) (hw:0≤w ∧ w<4*n) (hb:0≤b) (hne:v≠w)
    (hp:P073NodePrefix n w bits xs pr su ct):
    P073NodePrefix n w bits xs (replace_Znth (b*4*n+v) p pr)
      (replace_Znth (b*4*n+v) s su) (replace_Znth (b*4*n+v) c ct):=by
  have hn:0<n:=by omega
  intro d hd
  have hidx:b*4*n+v≠d*4*n+w:=by intro h;exact hne (packed_injective n b d v w hv hw h).2
  unfold P073Summary
  rw[read_replace_other pr _ _ p (by nlinarith) (by nlinarith) hidx,
    read_replace_other su _ _ s (by nlinarith) (by nlinarith) hidx,
    read_replace_other ct _ _ c (by nlinarith) (by nlinarith) hidx]
  exact hp d hd

theorem outside_restrict (n v l r u a c:Int) (opr osu oct oln pr su ct ln:List Int)
    (hembed:∀w lo hi,P073Desc u a c w lo hi → P073Desc v l r w lo hi)
    (hf:P073OutsideTree n u a c opr osu oct oln pr su ct ln):
    P073OutsideTree n v l r opr osu oct oln pr su ct ln:=by
  constructor
  · intro w hw hout;exact hf.1 w hw (by intro lo hi hd;exact hout lo hi (hembed w lo hi hd))
  · intro w b hw hb hout;exact hf.2 w b hw hb (by intro lo hi hd;exact hout lo hi (hembed w lo hi hd))

theorem outside_trans (n v l r:Int) (pr0 su0 ct0 ln0 pr1 su1 ct1 ln1 pr2 su2 ct2 ln2:List Int)
    (h1:P073OutsideTree n v l r pr0 su0 ct0 ln0 pr1 su1 ct1 ln1)
    (h2:P073OutsideTree n v l r pr1 su1 ct1 ln1 pr2 su2 ct2 ln2):
    P073OutsideTree n v l r pr0 su0 ct0 ln0 pr2 su2 ct2 ln2:=by
  constructor
  · intro w hw ho;exact (h2.1 w hw ho).trans (h1.1 w hw ho)
  · intro w b hw hb ho
    obtain ⟨a1,b1,c1⟩:=h1.2 w b hw hb ho
    obtain ⟨a2,b2,c2⟩:=h2.2 w b hw hb ho
    exact ⟨a2.trans a1,b2.trans b1,c2.trans c1⟩

theorem outside_root_write (n v l r:Int) (pr su ct ln:List Int) (hv:0≤v):
    P073OutsideTree n v l r pr su ct ln pr su ct (replace_Znth v (r-l) ln):=by
  constructor
  · intro w hw ho
    have hne:v≠w:=by intro he;subst w;exact ho l r (.here _ _ _)
    exact read_replace_other ln v w (r-l) hv hw.1 hne
  · intro w b hw hb ho;exact ⟨rfl,rfl,rfl⟩

theorem outside_node_frame (n v l r:Int) (pr su ct ln pr' su' ct':List Int)
    (hf:P073NodeFrame n v 17 pr su ct pr' su' ct'):
    P073OutsideTree n v l r pr su ct ln pr' su' ct' ln:=by
  refine ⟨by intro w hw ho;rfl,?_⟩
  intro w b hw hb ho
  have hne:w≠v:=by intro he;subst w;exact ho l r (.here _ _ _)
  exact hf b w hb hw (Or.inl hne)

theorem children_zero (n v l r:Int) (pr su ct ln:List Int) (hv:0<v) (hr:r-l>1)
    (hz:P073ZeroTree n v l r pr su ct ln):
    P073ZeroTree n (2*v) l ((l+r)/2) pr su ct (replace_Znth v (r-l) ln) ∧
    P073ZeroTree n (2*v+1) ((l+r)/2) r pr su ct (replace_Znth v (r-l) ln):=by
  constructor
  · intro w lo hi hd
    have hw:=desc_mono hd (by omega)
    obtain ⟨hln,hb⟩:=hz w lo hi (.left hr hd)
    exact ⟨by rw[read_replace_other ln v w (r-l) (by omega) (by omega) (by omega)];exact hln,hb⟩
  · intro w lo hi hd
    have hw:=desc_mono hd (by omega)
    obtain ⟨hln,hb⟩:=hz w lo hi (.right hr hd)
    exact ⟨by rw[read_replace_other ln v w (r-l) (by omega) (by omega) (by omega)];exact hln,hb⟩

theorem zero_after_disjoint (n v l r u a c:Int) (pr su ct ln pr' su' ct' ln':List Int)
    (hl:P073Layout n v l r) (hz:P073ZeroTree n v l r pr su ct ln)
    (hdis:∀w lo hi lo' hi',P073Desc v l r w lo hi → P073Desc u a c w lo' hi' → False)
    (hf:P073OutsideTree n u a c pr su ct ln pr' su' ct' ln'):
    P073ZeroTree n v l r pr' su' ct' ln':=by
  intro w lo hi hd
  have hw:=hl w lo hi hd
  have hout:∀lo' hi',¬P073Desc u a c w lo' hi':=by intro lo' hi' hh;exact hdis w lo hi lo' hi' hd hh
  obtain ⟨hln,hb⟩:=hz w lo hi hd
  refine ⟨(hf.1 w (by omega) hout).trans hln,?_⟩
  intro b hb'
  obtain ⟨hpr,hsu,hct⟩:=hf.2 w b (by omega) hb' hout
  rw[hpr,hsu,hct];exact hb b hb'

theorem tree_after_disjoint (n v l r u a c:Int) (xs pr su ct ln pr' su' ct' ln':List Int)
    (hl:P073Layout n v l r) (ht:P073Tree n v l r xs pr su ct ln)
    (hdis:∀w lo hi lo' hi',P073Desc v l r w lo hi → P073Desc u a c w lo' hi' → False)
    (hf:P073OutsideTree n u a c pr su ct ln pr' su' ct' ln'):
    P073Tree n v l r xs pr' su' ct' ln':=by
  intro w lo hi hd
  have hw:=hl w lo hi hd
  have hout:∀lo' hi',¬P073Desc u a c w lo' hi':=by intro lo' hi' hh;exact hdis w lo hi lo' hi' hd hh
  obtain ⟨hln,hb⟩:=ht w lo hi hd
  refine ⟨(hf.1 w (by omega) hout).trans hln,?_⟩
  intro b hb'
  obtain ⟨hpr,hsu,hct⟩:=hf.2 w b (by omega) hb' hout
  unfold P073Summary
  rw[hpr,hsu,hct];exact hb b hb'

theorem tree_parent (n v l r:Int) (xs pr su ct ln pr' su' ct':List Int)
    (hv:0<v) (hl:P073Layout n v l r) (hlen:Znth v ln 0=r-l)
    (hle:P073Tree n (2*v) l ((l+r)/2) xs pr su ct ln)
    (hri:P073Tree n (2*v+1) ((l+r)/2) r xs pr su ct ln)
    (hroot:P073NodePrefix n v 17 (sublist l r xs) pr' su' ct')
    (hf:P073NodeFrame n v 17 pr su ct pr' su' ct'):
    P073Tree n v l r xs pr' su' ct' ln:=by
  intro w lo hi hd
  have hw:=hl w lo hi hd
  cases hd with
  | here=>exact ⟨hlen,hroot⟩
  | left hr hd=>
    have hm:=desc_mono hd (by omega)
    obtain ⟨hln,hb⟩:=hle w lo hi hd
    refine ⟨hln,?_⟩
    intro b hb'
    obtain ⟨hpr,hsu,hct⟩:=hf b w hb' (by omega) (Or.inl (by omega))
    unfold P073Summary;rw[hpr,hsu,hct];exact hb b hb'
  | right hr hd=>
    have hm:=desc_mono hd (by omega)
    obtain ⟨hln,hb⟩:=hri w lo hi hd
    refine ⟨hln,?_⟩
    intro b hb'
    obtain ⟨hpr,hsu,hct⟩:=hf b w hb' (by omega) (Or.inl (by omega))
    unfold P073Summary;rw[hpr,hsu,hct];exact hb b hb'

theorem app_Znth1 {A:Type} (d:A) (xs ys:List A) (i:Int) (hi:0≤i ∧ i<Zlength xs):
    Znth i (xs++ys) d=Znth i xs d:=ListLib.app_Znth1 d xs ys i hi

theorem snoc_last {A:Type} (d x:A) (xs:List A):Znth (Zlength xs) (xs++[x]) d=x:=by
  rw[app_Znth2 d xs [x] (Zlength xs) (by omega),Int.sub_self]
  rfl

theorem history_init (initial:List Int) (updates:List (Int×Int)):P073History initial updates 0 initial []:=by
  exact ⟨[initial],rfl,rfl,rfl,by intro i hi;omega,rfl,by intro i hi;omega⟩

theorem history_snoc (initial current output:List Int) (updates:List (Int×Int)) (i answer:Int)
    (hi:0≤i) (hh:P073History initial updates i current output)
    (he:answer=AndExerciseSum (ApplyPointUpdate current (Znth i updates (0,0)))):
    P073History initial updates (i+1) (ApplyPointUpdate current (Znth i updates (0,0))) (output++[answer]):=by
  obtain ⟨st,hl,hfirst,hcur,hs,holen,ho⟩:=hh
  let next:=ApplyPointUpdate current (Znth i updates (0,0))
  have hlast:Znth (i+1) (st++[next]) []=next:=by rw[←hl];exact snoc_last [] next st
  refine ⟨st++[next],?_,?_,hlast,?_,?_,?_⟩
  · rw[Zlength_app,Zlength_cons,Zlength_nil,hl];omega
  · rw[app_Znth1 [] st [next] 0 (by omega)];exact hfirst
  · intro j hj
    by_cases heq:j=i
    · subst j
      rw[hlast,app_Znth1 [] st [next] i (by omega),hcur]
    · rw[app_Znth1 [] st [next] j (by omega),app_Znth1 [] st [next] (j+1) (by omega)]
      exact hs j (by omega)
  · rw[Zlength_app,Zlength_cons,Zlength_nil,holen];omega
  · intro j hj
    by_cases heq:j=i
    · subst j
      have hans:Znth i (output++[answer]) 0=answer:=by rw[←holen];exact snoc_last 0 answer output
      rw[hans,hlast];exact he
    · rw[app_Znth1 0 output [answer] j (by omega),app_Znth1 [] st [next] (j+1) (by omega)]
      exact ho j (by omega)

theorem replace_preserves_bounds (xs:List Int) (p x:Int) (hp:0≤p) (hx:0≤x ∧ x≤100000)
    (hb:∀i,0≤i ∧ i<Zlength xs → 0≤Znth i xs 0 ∧ Znth i xs 0≤100000):
    ∀i,0≤i ∧ i<Zlength (replace_Znth p x xs) →
      0≤Znth i (replace_Znth p x xs) 0 ∧ Znth i (replace_Znth p x xs) 0≤100000:=by
  intro i hi
  rw[Zlength_replace_Znth] at hi
  exact replace_bound xs p i x 100000 hp hi.1 hx (hb i hi)

theorem slice_replace_outside (xs:List Int) (p x lo hi:Int) (hp:0≤p)
    (hlo:0≤lo ∧ lo≤hi) (hhi:hi≤Zlength xs) (hout:p<lo ∨ hi≤p):
    sublist lo hi (replace_Znth p x xs)=sublist lo hi xs:=by
  apply (ListLib.list_eq_ext _ _ (0:Int)).mpr
  have hlen1:=sublist_length lo hi xs hlo hhi
  have hlen2:=sublist_length lo hi (replace_Znth p x xs) hlo (by rw[Zlength_replace_Znth];exact hhi)
  constructor
  · exact congrArg Int.ofNat (hlen2.trans hlen1.symm)
  · intro i hi'
    have hr:0≤i ∧ i<hi-lo:=by
      change 0≤i ∧ i<Int.ofNat (sublist lo hi (replace_Znth p x xs)).length at hi'
      rw[hlen2] at hi'
      simp only[Int.ofNat_eq_coe] at hi'
      omega
    change Znth i (sublist lo hi (replace_Znth p x xs)) 0=Znth i (sublist lo hi xs) 0
    rw[Znth_sublist 0 lo i hi _ hlo.1 hr,Znth_sublist 0 lo i hi _ hlo.1 hr,
      read_replace_other xs p (i+lo) x hp (by omega) (by omega)]

theorem singleton_update (xs:List Int) (l x:Int) (hl:0≤l ∧ l<Zlength xs):
    sublist l (l+1) (replace_Znth l x xs)=[x]:=by
  rw[sublist_single 0 l _ (by rw[Zlength_replace_Znth];exact hl),Znth_replace_Znth_Same 0 xs l x hl]

theorem unchanged_child (n v l r u a c p x:Int) (xs pr su ct ln pr' su' ct':List Int)
    (hlr:l<r) (hp:0≤p) (hxs:Zlength xs=n) (hl:P073Layout n v l r)
    (hout:p<l ∨ r≤p)
    (hdis:∀w lo hi lo' hi',P073Desc v l r w lo hi → P073Desc u a c w lo' hi' → False)
    (ht:P073Tree n v l r xs pr su ct ln) (hf:P073OutsideTree n u a c pr su ct ln pr' su' ct' ln):
    P073Tree n v l r (replace_Znth p x xs) pr' su' ct' ln:=by
  have hnew:=tree_after_disjoint n v l r u a c xs pr su ct ln pr' su' ct' ln hl ht hdis hf
  intro w lo hi hd
  have hdom:=desc_domains hd hlr
  have hbound:=hl w lo hi hd
  obtain ⟨hlen,hb⟩:=hnew w lo hi hd
  refine ⟨hlen,?_⟩
  intro b hb'
  rw[slice_replace_outside xs p x lo hi hp (by omega) (by omega) (by omega)]
  exact hb b hb'

theorem shift_right_nat (x b:Nat):Z.shiftr (x:Int) (b:Int)=((x>>>b:Nat):Int):=by
  cases b with
  | zero=>change ((x<<<0:Nat):Int)=((x>>>0:Nat):Int);rw[Nat.shiftLeft_zero,Nat.shiftRight_zero]
  | succ b=>rfl

theorem bit_extract (x b:Int) (hx:0≤x) (hb:0≤b):Z.land (Z.shiftr x b) 1=P073Indicator (Z.testbit x b):=by
  obtain ⟨x,rfl⟩:=Int.eq_ofNat_of_zero_le hx
  obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb
  rw[shift_right_nat,bit_indicator]
  change ((Nat.land (x>>>b) 1):Int)=((x/2^b%2:Nat):Int)
  have hh:Nat.land (x>>>b) 1=(x>>>b)%2:=Nat.and_one_is_mod _
  rw[hh,Nat.shiftRight_eq_div_pow]

theorem indicator_bounds (p:Bool):0≤P073Indicator p ∧ P073Indicator p≤1:=by cases p <;> decide

theorem shift_one (b:Int) (hb:0≤b):Z.shiftl 1 b=Z.pow 2 b:=by
  obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb
  change ((1<<<b:Nat):Int)=(2:Int)^b
  rw[Nat.one_shiftLeft];norm_cast

theorem power_bound (b:Int) (hb:0≤b ∧ b≤16):0≤Z.pow 2 b ∧ Z.pow 2 b≤65536:=by
  obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb.1
  change 0≤(2:Int)^b ∧ (2:Int)^b≤65536
  refine ⟨le_of_lt (Int.pow_pos (by omega)),?_⟩
  have hle:(2:Int)^b≤(2:Int)^16:=_root_.pow_le_pow_right₀ (by omega) (by omega)
  norm_num only[show (2:Int)^16=65536 by norm_num] at hle
  exact hle

theorem weighted_bound (xs:List Int) (b cap:Int) (hb:0≤b) (hc:0≤cap)
    (hcount:∀d,0≤d ∧ d<b → 0≤P073Count d xs ∧ P073Count d xs≤cap):
    0≤P073Weighted xs b ∧ P073Weighted xs b≤cap*(Z.pow 2 b-1):=by
  obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb
  induction b with
  | zero=>
    have hz:P073Weighted xs 0=0:=range_empty _ _ _ (by omega)
    change 0≤P073Weighted xs 0 ∧ P073Weighted xs 0≤cap*(1-1)
    rw[hz];constructor <;> omega
  | succ b ih=>
    have ih:=ih (by omega) (by intro d hd;exact hcount d (by omega))
    have hh:=hcount b (by omega)
    have hp:0<(2:Int)^b:=Int.pow_pos (by omega)
    change 0≤P073Weighted xs ((b:Int)+1) ∧ P073Weighted xs ((b:Int)+1)≤cap*((2:Int)^(b+1)-1)
    rw[weighted_step xs b (by omega),_root_.pow_succ]
    change 0≤P073Weighted xs b+P073Count b xs*(2:Int)^b ∧
      P073Weighted xs b+P073Count b xs*(2:Int)^b≤cap*((2:Int)^b*2-1)
    change 0≤P073Weighted xs b ∧ P073Weighted xs b≤cap*((2:Int)^b-1) at ih
    constructor <;> nlinarith

theorem root_count (n b:Int) (xs pr su ct ln:List Int) (hl:Zlength xs=n) (hb:0≤b ∧ b<17)
    (ht:P073Tree n 1 0 n xs pr su ct ln):Znth (b*4*n+1) ct 0=P073Count b xs:=by
  have hs:=(ht 1 0 n (.here _ _ _)).2 b hb
  rw[sublist_self xs n hl.symm] at hs
  exact hs.2.2

theorem tree_weighted_bound (n b:Int) (xs pr su ct ln:List Int) (hn:1≤n ∧ n≤100000)
    (hl:Zlength xs=n) (hb:0≤b ∧ b≤17) (ht:P073Tree n 1 0 n xs pr su ct ln)
    (hbuf:P073BufferBounds n pr su ct ln):0≤P073Weighted xs b ∧ P073Weighted xs b≤655361553550000:=by
  have hcap:0≤n*(n+1)/2 ∧ n*(n+1)/2≤5000050000:=by
    have hlo:0≤n*(n+1):=by nlinarith
    have hhi:n*(n+1)≤10000100000:=by nlinarith[mul_nonneg (show 0≤100000-n by omega) (show 0≤100001+n by omega)]
    omega
  have hcount:∀d,0≤d ∧ d<b → 0≤P073Count d xs ∧ P073Count d xs≤n*(n+1)/2:=by
    intro d hd
    rw[←root_count n d xs pr su ct ln hl (by omega) ht]
    exact (hbuf.1 (d*4*n+1) (by constructor <;> nlinarith)).2.2
  have hw:=weighted_bound xs b (n*(n+1)/2) hb.1 hcap.1 hcount
  have hp:0≤Z.pow 2 b ∧ Z.pow 2 b≤131072:=by
    obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb.1
    change 0≤(2:Int)^b ∧ (2:Int)^b≤131072
    have hm:(2:Int)^b≤(2:Int)^17:=_root_.pow_le_pow_right₀ (by omega) (by omega)
    norm_num only[show (2:Int)^17=131072 by norm_num] at hm
    exact ⟨le_of_lt (Int.pow_pos (by omega)),hm⟩
  exact ⟨hw.1,by nlinarith⟩


theorem zero_prefix (n v:Int) (xs pr su ct:List Int):P073NodePrefix n v 0 xs pr su ct:=by intro b hb;omega

theorem refl_frame (n v bits:Int) (pr su ct:List Int):P073NodeFrame n v bits pr su ct pr su ct:=by
  intro b w hb hw ho;exact ⟨rfl,rfl,rfl⟩

theorem frame_weaken (n v b:Int) (opr osu oct pr su ct:List Int)
    (hf:P073NodeFrame n v b opr osu oct pr su ct):P073NodeFrame n v (b+1) opr osu oct pr su ct:=by
  intro d w hd hw ho;exact hf d w hd hw (by omega)

theorem node_skip (n v b:Int) (xs pr su ct:List Int) (hp:P073NodePrefix n v b xs pr su ct)
    (hs:P073Summary b xs (Znth (b*4*n+v) pr 0) (Znth (b*4*n+v) su 0) (Znth (b*4*n+v) ct 0)):
    P073NodePrefix n v (b+1) xs pr su ct:=by
  intro d hd;by_cases he:d=b
  · subst d;exact hs
  · exact hp d (by omega)

theorem buffer_len_write (n v value:Int) (pr su ct ln:List Int) (hv:0≤v) (hval:0≤value ∧ value≤n)
    (hb:P073BufferBounds n pr su ct ln):P073BufferBounds n pr su ct (replace_Znth v value ln):=by
  refine ⟨hb.1,?_⟩
  intro k hk;exact replace_bound ln v k value n hv hk.1 hval (hb.2 k hk)

theorem tree_leaf (n v l r:Int) (xs pr su ct ln:List Int) (hr:r=l+1)
    (hl:Znth v ln 0=1) (hp:P073NodePrefix n v 17 (sublist l r xs) pr su ct):
    P073Tree n v l r xs pr su ct ln:=by
  intro w lo hi hd
  cases hd with
  | here=>exact ⟨by omega,hp⟩
  | left h _=>omega
  | right h _=>omega

theorem length_after_child (n v u l r:Int) (pr su ct ln pr' su' ct' ln':List Int)
    (hv:0≤v ∧ v<4*n) (hu:v<u)
    (hf:P073OutsideTree n u l r pr su ct ln pr' su' ct' ln'):
    Znth v ln' 0=Znth v ln 0:=by
  apply hf.1 v hv
  intro lo hi hd;have:=desc_mono hd (by omega);omega

theorem tree_children (n v l r:Int) (xs pr su ct ln:List Int) (hr:r-l>1)
    (ht:P073Tree n v l r xs pr su ct ln):
    P073Tree n (2*v) l ((l+r)/2) xs pr su ct ln ∧ P073Tree n (2*v+1) ((l+r)/2) r xs pr su ct ln:=by
  exact ⟨fun w lo hi hd=>ht w lo hi (.left hr hd),fun w lo hi hd=>ht w lo hi (.right hr hd)⟩

theorem slice_length (l r:Int) (xs:List Int) (hl:0≤l ∧ l≤r) (hr:r≤Zlength xs):
    Zlength (sublist l r xs)=r-l:=by
  change ((sublist l r xs).length:Int)=r-l
  rw[sublist_length l r xs hl hr,Int.toNat_of_nonneg (by omega)]

theorem midpoint_split (l r:Int) (xs:List Int) (hl:0≤l) (hr:l<r ∧ r≤Zlength xs):
    sublist l ((l+r)/2) xs++sublist ((l+r)/2) r xs=sublist l r xs:=by
  exact (sublist_split l r ((l+r)/2) xs (by omega) (by omega)).symm

theorem zero_buffers (n v l r:Int) (hn:0≤n):
    P073ZeroTree n v l r (repeat_Z 0 (68*n)) (repeat_Z 0 (68*n)) (repeat_Z 0 (68*n)) (repeat_Z 0 (4*n)) ∧
    P073BufferBounds n (repeat_Z 0 (68*n)) (repeat_Z 0 (68*n)) (repeat_Z 0 (68*n)) (repeat_Z 0 (4*n)):=by
  constructor
  · intro w lo hi hd
    constructor
    · exact Znth_repeat 0 _ _
    · intro b hb;exact ⟨Znth_repeat 0 _ _,Znth_repeat 0 _ _,Znth_repeat 0 _ _⟩
  · constructor
    · intro k hk
      have hz:Znth k (repeat_Z (0:Int) (68*n)) 0=0:=Znth_repeat 0 _ _
      rw[hz]
      exact ⟨⟨by omega,hn⟩,⟨by omega,hn⟩,⟨by omega,by exact Int.ediv_nonneg (by nlinarith) (by omega)⟩⟩
    · intro k hk
      have hz:Znth k (repeat_Z (0:Int) (4*n)) 0=0:=Znth_repeat 0 _ _
      rw[hz];exact ⟨by omega,hn⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P073_400E_inna_and_binary_logic_lib
