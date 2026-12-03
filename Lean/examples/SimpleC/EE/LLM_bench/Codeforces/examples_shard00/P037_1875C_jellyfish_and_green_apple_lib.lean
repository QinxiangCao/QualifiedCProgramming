import SimpleC.SL.LeanPrinterPrelude
import compcert.lib.ZArithCompat
import SumLib.ZRange
import MaxMinLib.MaxMin
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Perm.Subperm
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib
open AUXLib MaxMinLib SumLib
set_option maxHeartbeats 600000
noncomputable local instance (P:Prop):Decidable P:=Classical.propDecidable P

def Zmap_range {A:Type} (f:Int → A) (n:Int):List A:=(Zrange 0 n).map f
def OneAppleCut (before after:List Int):Prop:=∃pre e post,before=pre++e::post ∧ after=pre++[e+1,e+1]++post
def Mass (depth:Int) (pieces:List Int):Int:=(pieces.map (fun e=>Z.pow 2 (depth-e))).sum
def EqualDyadicShares (m:Int) (pieces:List Int):Prop:=∃shares depth,
  Zlength shares=m ∧ pieces.Perm shares.flatten ∧ Forall (fun e=>0≤e ∧ e≤depth) pieces ∧
  ∀i j,0≤i ∧ i<m → 0≤j ∧ j<m → Mass depth (Znth i shares [])=Mass depth (Znth j shares [])
def AchievableAppleDivision (n m cuts:Int):Prop:=∃states:List (List Int),
  Zlength states=cuts+1 ∧ Znth 0 states []=Zmap_range (fun _=>(0:Int)) n ∧
  (∀i,0≤i ∧ i<cuts → OneAppleCut (Znth i states []) (Znth (i+1) states [])) ∧
  EqualDyadicShares m (Znth cuts states [])
def Spec (n m out:Int):Prop:=min_value_of_subset (·≤·)
  (fun cuts=>0≤cuts ∧ AchievableAppleDivision n m cuts) (fun cuts=>cuts) out ∨
  (out = -1 ∧ ∀cuts,¬(0≤cuts ∧ AchievableAppleDivision n m cuts))
def GcdValue (a b:Int):Int:=Z.gcd a b
def PowerOfTwo (x:Int):Prop:=∃k:Int,0≤k ∧ x=Z.pow 2 k
def DyadicResidue (start modulus i:Int):Int:=(Z.pow 2 i*start)%modulus
def DyadicRemainderPrefix (start modulus current total:Int):Prop:=∃k:Int,
  0≤k ∧ current=DyadicResidue start modulus k ∧ total=(Zmap_range (fun i=>DyadicResidue start modulus i) k).sum

theorem pow_nat (k:Nat):Z.pow 2 k=(2:Int)^k:=rfl
theorem pow_nonneg (k:Int):0≤Z.pow 2 k:=by
  cases k with
  | ofNat k=>exact _root_.pow_nonneg (by omega) _
  | negSucc k=>rfl

theorem pow_pos (k:Int) (hk:0≤k):0<Z.pow 2 k:=by
  obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le hk
  exact Int.pow_pos (by omega)

theorem pow_succ (k:Int) (hk:0≤k):Z.pow 2 (k+1)=2*Z.pow 2 k:=by
  obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le hk
  change (2:Int)^(k+1)=2*2^k
  rw[_root_.pow_succ];ring

theorem pow_add (a b:Int) (ha:0≤a) (hb:0≤b):Z.pow 2 (a+b)=Z.pow 2 a*Z.pow 2 b:=by
  obtain ⟨a,rfl⟩:=Int.eq_ofNat_of_zero_le ha
  obtain ⟨b,rfl⟩:=Int.eq_ofNat_of_zero_le hb
  exact _root_.pow_add _ _ _

theorem rem_eq_mod (a b:Int) (ha:0≤a):Z.rem a b=a%b:=Int.tmod_eq_emod_of_nonneg ha

theorem gcd_step (a b:Int) (hb:b≠0):GcdValue b (Z.rem a b)=GcdValue a b:=by
  unfold GcdValue
  rw[Z.gcd_comm b,Z.gcd_rem a b hb,Z.gcd_comm b a]

theorem gcd_zero (a:Int) (ha:0≤a):GcdValue a 0=a:=by
  exact (Z.gcd_0_r a).trans ((Z.abs_eq_iff a).mpr ha)

theorem gcd_positive (n m:Int) (hn:0<n):0<GcdValue n m:=by
  have h:=Z.gcd_nonneg n m
  have hne:GcdValue n m≠0:=by intro he;have:=Z.gcd_eq_0_l n m he;omega
  change 0≤GcdValue n m at h
  omega

theorem quotient_bounds (n m:Int) (hn:0<n) (hm:0<m):
    0<GcdValue n m ∧ 1≤Z.quot m (GcdValue n m) ∧ Z.quot m (GcdValue n m)≤m:=by
  have hg:=gcd_positive n m hn
  obtain ⟨q,hq⟩:=Z.gcd_divide_r n m
  change m=q*GcdValue n m at hq
  have hquot:Z.quot m (GcdValue n m)=q:=by
    calc
      _=Z.quot (q*GcdValue n m) (GcdValue n m):=congrArg (fun z=>Z.quot z (GcdValue n m)) hq
      _=q:=Z.quot_mul _ _ (ne_of_gt hg)
  rw[hquot]
  refine ⟨hg,?_,?_⟩ <;> nlinarith

theorem and_pred_nat (n:Nat) (hn:0<n) (hand:n &&& (n-1)=0):∃k:Nat,n=2^k:=by
  induction n using Nat.strong_induction_on with
  | h n ih=>
    by_cases hone:n=1
    · exact ⟨0,by omega⟩
    have hd:=congrArg (fun x:Nat=>x/2) hand
    change (n &&& (n-1))/2=0 at hd
    rw[Nat.and_div_two] at hd
    by_cases he:n%2=0
    · have hhalf:0<n/2:=by omega
      have hpred:(n-1)/2=n/2-1:=by omega
      rw[hpred] at hd
      obtain ⟨k,hk⟩:=ih (n/2) (by omega) hhalf hd
      refine ⟨k+1,?_⟩
      rw[_root_.pow_succ,←hk];omega
    · have hpred:(n-1)/2=n/2:=by omega
      rw[hpred,Nat.and_self] at hd
      omega

theorem and_pred_power (x:Int) (hx:0<x) (hand:Z.land x (x-1)=0):PowerOfTwo x:=by
  obtain ⟨n,rfl⟩:=Int.eq_ofNat_of_zero_le (show 0≤x by omega)
  have he:(n:Int)-1=((n-1:Nat):Int):=by omega
  rw[he] at hand
  have hh:n &&& (n-1)=0:=by
    change ((n &&& (n-1):Nat):Int)=0 at hand
    exact_mod_cast hand
  obtain ⟨k,hk⟩:=and_pred_nat n (by omega) hh
  refine ⟨k,by omega,?_⟩
  rw[pow_nat,hk];exact_mod_cast (rfl:2^k=2^k)

theorem power_and_pred (x:Int) (hp:PowerOfTwo x):Z.land x (x-1)=0:=by
  obtain ⟨k,hk,rfl⟩:=hp
  obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le hk
  have hp:(2:Nat)^k>0:=Nat.pow_pos (by omega)
  have he:Z.pow 2 (k:Int)=((2^k:Nat):Int):=by simp only[pow_nat,Nat.cast_pow,Nat.cast_ofNat]
  rw[he]
  have hs:((2^k:Nat):Int)-1=((2^k-1:Nat):Int):=by omega
  rw[hs]
  change ((2^k &&& (2^k-1):Nat):Int)=0
  rw[Nat.and_two_pow_sub_one_eq_mod,Nat.mod_self];rfl

def Cost:Nat → Int → Int
  | 0,x=>x
  | k+1,x=>x%2+Cost k (x/2)

theorem mass_nil (d:Int):Mass d []=0:=rfl
theorem mass_cons (d e:Int) (xs:List Int):Mass d (e::xs)=Z.pow 2 (d-e)+Mass d xs:=rfl
theorem mass_app (d:Int) (xs ys:List Int):Mass d (xs++ys)=Mass d xs+Mass d ys:=by
  simp only[Mass,List.map_append,List.sum_append]

theorem mass_nonneg (d:Int) (xs:List Int):0≤Mass d xs:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>rw[mass_cons];have:=pow_nonneg (d-e);omega

theorem mass_perm (d:Int) {xs ys:List Int} (hp:xs.Perm ys):Mass d xs=Mass d ys:=by
  exact (hp.map _).sum_eq

theorem mass_lift (k:Nat) (xs:List Int) (hb:∀e∈xs,0≤e ∧ e≤(k:Int)):
    Mass (k+1) xs=2*Mass k xs:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    have he:=hb e (List.mem_cons_self)
    have ht:=ih (by intro x hx;exact hb x (List.mem_cons_of_mem _ hx))
    rw[mass_cons,mass_cons,ht]
    have hp:((k:Int)+1)-e=((k:Int)-e)+1:=by omega
    rw[hp,pow_succ _ (by omega)];ring

theorem mass_replicate (d:Int) (n:Nat):Mass d (List.replicate n d)=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw[List.replicate_succ,mass_cons,Int.sub_self];change 1+Mass d (List.replicate n d)=(n+1:Nat);rw[ih];omega

theorem mass_zero (xs:List Int) (h:∀e∈xs,e=0):Mass 0 xs=Zlength xs:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    have he:=h e (List.mem_cons_self)
    rw[mass_cons,he,Zlength_cons,ih (by intro e he;exact h e (List.mem_cons_of_mem _ he))]
    change 1+Zlength xs=Zlength xs+1
    omega

theorem split_depth (k:Nat) (xs:List Int) (hb:∀e∈xs,0≤e ∧ e≤(k+1:Nat)):
    ∃u:Nat,∃lower:List Int,
      xs.Perm (List.replicate u ((k+1:Nat):Int)++lower) ∧
      Zlength xs=(u:Int)+Zlength lower ∧
      (∀e∈lower,0≤e ∧ e≤(k:Int)) ∧ Mass (k+1) xs=(u:Int)+2*Mass k lower:=by
  induction xs with
  | nil=>exact ⟨0,[],List.Perm.refl _,rfl,(by intro e he;cases he),rfl⟩
  | cons e xs ih=>
    have he:=hb e (List.mem_cons_self)
    obtain ⟨u,lower,hp,hl,hlb,hm⟩:=ih (by intro x hx;exact hb x (List.mem_cons_of_mem _ hx))
    by_cases ht:e=(k+1:Nat)
    · subst e
      refine ⟨u+1,lower,?_,?_,hlb,?_⟩
      · exact hp.cons _
      · rw[Zlength_cons,hl];omega
      · rw[mass_cons,hm];have hz:((k:Int)+1)-((k+1:Nat):Int)=0:=by omega
        rw[hz];change 1+((u:Int)+2*Mass k lower)=((u+1:Nat):Int)+2*Mass k lower;omega
    · refine ⟨u,e::lower,?_,?_,?_,?_⟩
      · exact (hp.cons e).trans (List.perm_middle.symm)
      · rw[Zlength_cons,Zlength_cons,hl];omega
      · intro x hx;rcases List.mem_cons.mp hx with hx|hx
        · subst x;omega
        · exact hlb x hx
      · rw[mass_cons,mass_cons,hm]
        have hsub:((k:Int)+1)-e=((k:Int)-e)+1:=by omega
        rw[hsub,pow_succ _ (by omega)];ring

theorem pieces_lower (k:Nat) (xs:List Int) (hb:∀e∈xs,0≤e ∧ e≤(k:Int)):
    Cost k (Mass k xs)≤Zlength xs:=by
  induction k generalizing xs with
  | zero=>change Mass 0 xs≤Zlength xs;rw[mass_zero xs (by intro e he;have:=hb e he;omega)]
  | succ k ih=>
    obtain ⟨u,lower,hp,hl,hlb,hm⟩:=split_depth k xs hb
    let merged:=lower++List.replicate (u/2) (k:Int)
    have hmb:∀e∈merged,0≤e ∧ e≤(k:Int):=by
      intro e he
      rcases List.mem_append.mp he with he|he
      · exact hlb e he
      · have he: e=(k:Int):=(List.mem_replicate.mp he).2;subst e;omega
    have him:=ih merged hmb
    have hmass:Mass k merged=Mass k lower+((u/2:Nat):Int):=by
      rw[mass_app,mass_replicate]
    have hlen:Zlength merged=Zlength lower+((u/2:Nat):Int):=by
      change ((lower++List.replicate (u/2) (k:Int)).length:Int)=(lower.length:Int)+((u/2:Nat):Int)
      rw[List.length_append,List.length_replicate,Nat.cast_add]
    rw[hmass,hlen] at him
    change (Mass (k+1) xs)%2+Cost k ((Mass (k+1) xs)/2)≤Zlength xs
    rw[hm,hl]
    have hdiv:((u:Int)+2*Mass k lower)/2=Mass k lower+((u/2:Nat):Int):=by omega
    have hmod:((u:Int)+2*Mass k lower)%2=(u:Int)%2:=by omega
    rw[hdiv,hmod]
    omega

theorem minimal_repr (k:Nat) (q:Int) (hq:0≤q):∃xs:List Int,
    (∀e∈xs,0≤e ∧ e≤(k:Int)) ∧ Mass k xs=q ∧ Zlength xs=Cost k q:=by
  induction k generalizing q with
  | zero=>
    refine ⟨List.replicate q.toNat 0,?_,?_,?_⟩
    · intro e he;have he: e=0:=(List.mem_replicate.mp he).2;subst e;omega
    · change Mass 0 (List.replicate q.toNat 0)=q
      rw[mass_replicate];omega
    · change ((List.replicate q.toNat (0:Int)).length:Int)=q
      rw[List.length_replicate];omega
  | succ k ih=>
    obtain ⟨lower,hb,hm,hl⟩:=ih (q/2) (by omega)
    refine ⟨lower++List.replicate (q%2).toNat ((k+1:Nat):Int),?_,?_,?_⟩
    · intro e he;rcases List.mem_append.mp he with he|he
      · have:=hb e he;omega
      · have he:e=((k+1:Nat):Int):=(List.mem_replicate.mp he).2;subst e;omega
    · rw[mass_app];change Mass ((k:Int)+1) lower+Mass ((k+1:Nat):Int) (List.replicate (q%2).toNat ((k+1:Nat):Int))=q
      rw[mass_lift k lower hb,mass_replicate,hm];omega
    · rw[Zlength_app,hl]
      change Cost k (q/2)+((List.replicate (q%2).toNat ((k+1:Nat):Int)).length:Int)=q%2+Cost k (q/2)
      rw[List.length_replicate];omega

inductive Trace:List Int → Int → List Int → Prop
  | refl (p):Trace p 0 p
  | step {p q r k}:OneAppleCut p q → Trace q k r → Trace p (k+1) r

theorem cut_length {p q:List Int} (h:OneAppleCut p q):Zlength q=Zlength p+1:=by
  obtain ⟨pre,e,post,rfl,rfl⟩:=h
  simp only[Zlength_app,Zlength_cons,Zlength_nil]
  omega

theorem trace_length {p q:List Int} {k:Int} (h:Trace p k q):Zlength q=Zlength p+k:=by
  induction h with
  | refl=>omega
  | step hs ht ih=>have:=cut_length hs;omega

theorem trace_nonneg {p q:List Int} {k:Int} (h:Trace p k q):0≤k:=by
  induction h with
  | refl=>omega
  | step hs ht ih=>omega

theorem trace_trans {p q r:List Int} {j k:Int} (h1:Trace p j q) (h2:Trace q k r):Trace p (j+k) r:=by
  induction h1 with
  | refl=>simpa only[Int.zero_add] using h2
  | @step p q r j hs ht ih=>have hh:=Trace.step hs (ih h2);convert hh using 1 <;> omega

theorem cut_mass_back (d:Int) {p q:List Int} (hc:OneAppleCut p q) (hu:∀e∈q,e≤d):
    (∀e∈p,e≤d) ∧ Mass d p=Mass d q:=by
  obtain ⟨pre,e,post,rfl,rfl⟩:=hc
  have he:e+1≤d:=hu (e+1) (List.mem_append_left post (List.mem_append_right pre List.mem_cons_self))
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hu x (List.mem_append_left post (List.mem_append_left _ hx))
    · rcases List.mem_cons.mp hx with hx|hx
      · subst x;omega
      · exact hu x (List.mem_append_right _ hx)
  · rw[mass_app,mass_app,mass_app,mass_cons,mass_cons,mass_cons,mass_nil]
    have hd:d-e=(d-(e+1))+1:=by omega
    rw[hd,pow_succ _ (by omega)];ring

theorem trace_mass_back (d:Int) {p q:List Int} {k:Int} (ht:Trace p k q) (hu:∀e∈q,e≤d):
    (∀e∈p,e≤d) ∧ Mass d p=Mass d q:=by
  induction ht with
  | refl=>exact ⟨hu,rfl⟩
  | step hs ht ih=>
    have hi:=ih hu
    have hh:=cut_mass_back d hs hi.1
    exact ⟨hh.1,hh.2.trans hi.2⟩

theorem trace_history {steps:Int} {p q:List Int} (ht:Trace p steps q):
    ∃st:List (List Int),Zlength st=steps+1 ∧ Znth 0 st []=p ∧
      (∀i,0≤i ∧ i<steps → OneAppleCut (Znth i st []) (Znth (i+1) st [])) ∧ Znth steps st []=q:=by
  induction ht with
  | refl p=>exact ⟨[p],rfl,rfl,by intro i hi;omega,rfl⟩
  | @step p q r k hs ht ih=>
    obtain ⟨st,hl,hfirst,hsteps,hlast⟩:=ih
    have hk:=trace_nonneg ht
    refine ⟨p::st,by rw[Zlength_cons,hl],rfl,?_,?_⟩
    · intro i hi
      by_cases hz:i=0
      · subst i
        change OneAppleCut p (Znth 0 st [])
        rw[hfirst]
        exact hs
      · rw[Znth_cons [] i p st (by omega),Znth_cons [] (i+1) p st (by omega)]
        have hh:=hsteps (i-1) (by omega)
        simpa only[Int.sub_add_cancel,Int.add_sub_cancel] using hh
    · rw[Znth_cons [] (k+1) p st (by omega),Int.add_sub_cancel]
      exact hlast

theorem indexed_trace (st:List (List Int)) (k:Nat)
    (hs:∀i,0≤i ∧ i<(k:Int) → OneAppleCut (Znth i st []) (Znth (i+1) st [])):
    Trace (Znth 0 st []) k (Znth k st []):=by
  induction k with
  | zero=>exact Trace.refl _
  | succ k ih=>
    have hp:=ih (by intro i hi;exact hs i (by omega))
    have hstep:=Trace.step (hs k (by omega)) (Trace.refl _)
    have hh:=trace_trans hp hstep
    simpa only[Nat.cast_add,Nat.cast_one] using hh

theorem range_aux_length (lo:Int) (k:Nat):(Zrange_aux lo k).length=k:=by
  induction k generalizing lo with
  | zero=>rfl
  | succ k ih=>rw[Zrange_aux,List.length_cons,ih]

theorem initial_eq (n:Int):Zmap_range (fun _=>(0:Int)) n=List.replicate n.toNat 0:=by
  unfold Zmap_range Zrange
  rw[Int.sub_zero]
  have hall:∀lo k,(Zrange_aux lo k).map (fun _=>(0:Int))=List.replicate k (0:Int):=by
    intro lo k
    induction k generalizing lo with
    | zero=>rfl
    | succ k ih=>rw[Zrange_aux,List.map_cons,List.replicate_succ,ih]
  exact hall _ _

theorem initial_length (n:Int) (hn:0≤n):Zlength (Zmap_range (fun _=>(0:Int)) n)=n:=by
  rw[initial_eq]
  change ((List.replicate n.toNat (0:Int)).length:Int)=n
  rw[List.length_replicate];omega

theorem initial_mass (n d:Int) (hn:0≤n):Mass d (Zmap_range (fun _=>(0:Int)) n)=n*Z.pow 2 d:=by
  rw[initial_eq]
  have hh:∀k:Nat,Mass d (List.replicate k 0)=(k:Int)*Z.pow 2 d:=by
    intro k
    induction k with
    | zero=>simp only[List.replicate_zero,mass_nil,Nat.cast_zero,Int.zero_mul]
    | succ k ih=>rw[List.replicate_succ,mass_cons,Int.sub_zero,ih];push_cast;ring
  rw[hh,Int.toNat_of_nonneg hn]

theorem initial_mem (n:Int) (hn:0<n):0∈Zmap_range (fun _=>(0:Int)) n:=by
  rw[initial_eq]
  exact List.mem_replicate.mpr ⟨by omega,rfl⟩

theorem achieve_trace (n m cuts:Int) (hc:0≤cuts) (ha:AchievableAppleDivision n m cuts):
    ∃pieces,Trace (Zmap_range (fun _=>(0:Int)) n) cuts pieces ∧ EqualDyadicShares m pieces:=by
  obtain ⟨st,hl,hfirst,hs,he⟩:=ha
  refine ⟨Znth cuts st [],?_,he⟩
  have hh:=indexed_trace st cuts.toNat (by intro i hi;exact hs i (by omega))
  simpa only[Int.toNat_of_nonneg hc,hfirst] using hh

theorem trace_achieve (n m cuts:Int) (pieces:List Int)
    (ht:Trace (Zmap_range (fun _=>(0:Int)) n) cuts pieces) (he:EqualDyadicShares m pieces):AchievableAppleDivision n m cuts:=by
  obtain ⟨st,hl,hfirst,hs,hlast⟩:=trace_history ht
  exact ⟨st,hl,hfirst,hs,by rw[hlast];exact he⟩

theorem member_index {A:Type} (xs:List A) (x d:A) (hx:x∈xs):∃i:Int,0≤i ∧ i<Zlength xs ∧ Znth i xs d=x:=by
  obtain ⟨i,hi,hx⟩:=List.mem_iff_getElem.mp hx
  refine ⟨i,by omega,by change (i:Int)<(xs.length:Int);omega,?_⟩
  change xs.getD i d=x
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  exact hx

theorem shares_mass (d w:Int) (shares:List (List Int)) (he:∀s∈shares,Mass d s=w):
    Mass d shares.flatten=Zlength shares*w:=by
  induction shares with
  | nil=>change 0=0*w;omega
  | cons s ss ih=>
    rw[List.flatten_cons,mass_app,he s List.mem_cons_self,ih (by intro s hs;exact he s (List.mem_cons_of_mem _ hs)),Zlength_cons]
    ring

theorem shares_length_lower (c:Int) (shares:List (List Int)) (he:∀s∈shares,c≤Zlength s):
    Zlength shares*c≤Zlength shares.flatten:=by
  induction shares with
  | nil=>change 0*c≤0;omega
  | cons s ss ih=>
    have hh:=ih (by intro s hs;exact he s (List.mem_cons_of_mem _ hs))
    have hs:=he s List.mem_cons_self
    rw[List.flatten_cons,Zlength_app,Zlength_cons]
    nlinarith

theorem equal_summary (m d:Int) (pieces:List Int) (shares:List (List Int)) (hm:0<m)
    (hl:Zlength shares=m) (hp:pieces.Perm shares.flatten)
    (hb:Forall (fun e=>0≤e ∧ e≤d) pieces)
    (he:∀i j,0≤i ∧ i<m → 0≤j ∧ j<m → Mass d (Znth i shares [])=Mass d (Znth j shares [])):
    let w:=Mass d (Znth 0 shares [])
    0≤w ∧ Mass d pieces=m*w ∧ (0≤d → m*Cost d.toNat w≤Zlength pieces):=by
  dsimp only
  have heach:∀s∈shares,Mass d s=Mass d (Znth 0 shares []):=by
    intro s hs
    obtain ⟨i,hi,hil,hread⟩:=member_index shares s [] hs
    rw[←hread]
    exact he i 0 (by omega) (by omega)
  refine ⟨mass_nonneg _ _,?_,?_⟩
  · rw[mass_perm d hp,shares_mass d _ shares heach,hl]
  · intro hd
    have hh:∀s∈shares,Cost d.toNat (Mass d (Znth 0 shares []))≤Zlength s:=by
      intro s hs
      have hsb:∀e∈s,0≤e ∧ e≤(d.toNat:Int):=by
        intro e hee
        have hmem:e∈pieces:=hp.mem_iff.mpr (List.mem_flatten.mpr ⟨s,hs,hee⟩)
        have hh:=hb.mem hmem
        simpa only[Int.toNat_of_nonneg hd] using hh
      have hlo:=pieces_lower d.toNat s hsb
      simpa only[Int.toNat_of_nonneg hd,heach s hs] using hlo
    have hc:=shares_length_lower _ shares hh
    rw[hl] at hc
    have hlen:Zlength pieces=Zlength shares.flatten:=by exact congrArg Int.ofNat hp.length_eq
    omega

theorem achievable_mass_lower (n m cuts:Int) (hn:0<n) (hm:0<m) (hc:0≤cuts)
    (ha:AchievableAppleDivision n m cuts):∃d w:Int,0≤d ∧ 0≤w ∧
      n*Z.pow 2 d=m*w ∧ m*Cost d.toNat w≤n+cuts:=by
  obtain ⟨pieces,ht,shares,d,hl,hp,hb,he⟩:=achieve_trace n m cuts hc ha
  have hback:=trace_mass_back d ht (by intro e he;exact (hb.mem he).2)
  have hd:0≤d:=hback.1 0 (initial_mem n hn)
  obtain ⟨hw,hmass,hlower⟩:=equal_summary m d pieces shares hm hl hp hb he
  refine ⟨d,Mass d (Znth 0 shares []),hd,hw,?_,?_⟩
  · rw[←hmass,←hback.2,initial_mass n d (by omega)]
  · have hlen:=trace_length ht
    rw[initial_length n (by omega)] at hlen
    have hh:=hlower hd
    omega

theorem batch_cut (e:Int) (r:Nat) (current rest:List Int)
    (hp:current.Perm (List.replicate r e++rest)):
    ∃cuts final,Trace current cuts final ∧ final.Perm (List.replicate (2*r) (e+1)++rest):=by
  induction r generalizing current rest with
  | zero=>exact ⟨0,current,Trace.refl _,hp⟩
  | succ r ih=>
    have hein:e∈current:=hp.mem_iff.mpr (List.mem_append_left _ (List.mem_replicate.mpr ⟨by omega,rfl⟩))
    obtain ⟨pre,post,rfl⟩:=List.mem_iff_append.mp hein
    have hremove:(pre++post).Perm (List.replicate r e++rest):=by
      apply List.Perm.cons_inv (a:=e)
      exact List.perm_middle.symm.trans hp
    let next:=pre++[e+1,e+1]++post
    have hs:OneAppleCut (pre++e::post) next:=⟨pre,e,post,rfl,rfl⟩
    have hn:next.Perm (List.replicate r e++([e+1,e+1]++rest)):=by
      have h1:next.Perm ([e+1,e+1]++(pre++post)):=by
        simpa only[next,List.append_assoc] using
          (List.perm_append_comm (l₁:=pre) (l₂:=[e+1,e+1])).append_right post
      have h2:([e+1,e+1]++(pre++post)).Perm ([e+1,e+1]++(List.replicate r e++rest)):=hremove.append_left _
      exact h1.trans (h2.trans (List.perm_append_comm_assoc _ _ _))
    obtain ⟨cuts,final,ht,hf⟩:=ih next ([e+1,e+1]++rest) hn
    refine ⟨cuts+1,final,Trace.step hs ht,?_⟩
    have heq:2*(r+1)=2*r+2:=by omega
    rw[heq,List.replicate_add,List.append_assoc]
    exact hf

theorem zero_list (xs:List Int) (hz:∀e∈xs,e=0):xs=List.replicate xs.length 0:=by
  induction xs with
  | nil=>rfl
  | cons e xs ih=>
    have he:=hz e List.mem_cons_self
    rw[List.length_cons,List.replicate_succ,he]
    exact congrArg (List.cons 0) (ih (by intro e he;exact hz e (List.mem_cons_of_mem _ he)))

theorem target_reachable (k:Nat) (n:Int) (target:List Int) (hn:0≤n)
    (hb:∀e∈target,0≤e ∧ e≤(k:Int)) (hm:Mass k target=n*(2:Int)^k):
    ∃cuts final,Trace (List.replicate n.toNat 0) cuts final ∧ final.Perm target:=by
  induction k generalizing target with
  | zero=>
    have hz:∀e∈target,e=0:=by intro e he;have:=hb e he;omega
    have he:Zlength target=n:=by
      change Mass 0 target=n*1 at hm
      rw[mass_zero target hz] at hm
      omega
    refine ⟨0,List.replicate n.toNat 0,Trace.refl _,?_⟩
    have hlen:target.length=n.toNat:=by change (target.length:Int)=n at he;omega
    rw[zero_list target hz,hlen]
  | succ k ih=>
    obtain ⟨u,lower,hp,hl,hlb,hdecomp⟩:=split_depth k target hb
    have hpow:(2:Int)^(k+1)=2*(2:Int)^k:=by rw[_root_.pow_succ];ring
    change Mass ((k:Int)+1) target=n*(2:Int)^(k+1) at hm
    rw[hdecomp,hpow] at hm
    have hu0:(u:Int)=2*(n*(2:Int)^k-Mass k lower):=by nlinarith
    have hu:(u:Int)=2*((u/2:Nat):Int):=by omega
    let merged:=lower++List.replicate (u/2) (k:Int)
    have hmb:∀e∈merged,0≤e ∧ e≤(k:Int):=by
      intro e he;rcases List.mem_append.mp he with he|he
      · exact hlb e he
      · have he:e=(k:Int):=(List.mem_replicate.mp he).2;subst e;omega
    have hmm:Mass k merged=n*(2:Int)^k:=by
      rw[mass_app,mass_replicate]
      nlinarith
    obtain ⟨cuts,current,ht,hc⟩:=ih merged hmb hmm
    have hc':current.Perm (List.replicate (u/2) (k:Int)++lower):=hc.trans List.perm_append_comm
    obtain ⟨more,final,htf,hf⟩:=batch_cut k (u/2) current lower hc'
    refine ⟨cuts+more,final,trace_trans ht htf,?_⟩
    have huc:2*(u/2)=u:=by omega
    rw[huc] at hf
    exact hf.trans hp.symm

theorem replicate_flat_length (xs:List Int) (n:Nat):
    Zlength (List.replicate n xs).flatten=(n:Int)*Zlength xs:=by
  induction n with
  | zero=>change 0=0*Zlength xs;omega
  | succ n ih=>rw[List.replicate_succ,List.flatten_cons,Zlength_app,ih];push_cast;ring

theorem replicate_flat_mass (xs:List Int) (n:Nat) (d:Int):
    Mass d (List.replicate n xs).flatten=(n:Int)*Mass d xs:=by
  induction n with
  | zero=>change 0=0*Mass d xs;omega
  | succ n ih=>rw[List.replicate_succ,List.flatten_cons,mass_app,ih];push_cast;ring

theorem equal_division_exists (n m:Int) (k:Nat) (w:Int) (hn:0≤n) (hm:0<m) (hw:0≤w)
    (heq:n*(2:Int)^k=m*w):
    0≤m*Cost k w-n ∧ AchievableAppleDivision n m (m*Cost k w-n):=by
  obtain ⟨repr,hb,hr,hl⟩:=minimal_repr k w hw
  let shares:=List.replicate m.toNat repr
  let target:=shares.flatten
  have htbound:∀e∈target,0≤e ∧ e≤(k:Int):=by
    intro e he
    obtain ⟨sh,hsh,he⟩:=List.mem_flatten.mp he
    have hsh:sh=repr:=(List.mem_replicate.mp hsh).2
    exact hb e (hsh ▸ he)
  have hmass:Mass k target=n*(2:Int)^k:=by
    rw[replicate_flat_mass,Int.toNat_of_nonneg (le_of_lt hm),hr,heq]
  obtain ⟨cuts,final,htrace,hperm⟩:=target_reachable k n target hn htbound hmass
  have hlen:Zlength final=m*Cost k w:=by
    have he:Zlength final=Zlength target:=congrArg Int.ofNat hperm.length_eq
    rw[he,replicate_flat_length,Int.toNat_of_nonneg (le_of_lt hm),hl]
  have hc:cuts=m*Cost k w-n:=by
    have hh:=trace_length htrace
    have hin:Zlength (List.replicate n.toNat (0:Int))=n:=by
      change ((List.replicate n.toNat (0:Int)).length:Int)=n
      rw[List.length_replicate];omega
    omega
  have htrace':Trace (Zmap_range (fun _=>(0:Int)) n) (m*Cost k w-n) final:=by
    rw[initial_eq];simpa only[hc] using htrace
  refine ⟨trace_nonneg htrace',trace_achieve n m _ final htrace' ?_⟩
  refine ⟨shares,k,?_,hperm,?_,?_⟩
  · change ((List.replicate m.toNat repr).length:Int)=m
    rw[List.length_replicate];omega
  · exact (Forall.iff_forall_mem).mpr (by intro e he;exact htbound e (hperm.mem_iff.mp he))
  · intro i j hi hj
    have hread:∀t,0≤t ∧ t<m → Znth t shares []=repr:=by
      intro t ht
      change (List.replicate m.toNat repr).getD t.toNat []=repr
      rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp only[List.length_replicate];omega),Option.getD_some]
      exact List.getElem_replicate _
    rw[hread i hi,hread j hj]

theorem cost_shift (k:Nat) (a q:Int):Cost k (a*(2:Int)^k+q)=a+Cost k q:=by
  induction k generalizing q with
  | zero=>simp only[Cost,_root_.pow_zero,Int.mul_one]
  | succ k ih=>
    have he:(2:Int)^(k+1)=2*(2:Int)^k:=by rw[_root_.pow_succ];ring
    rw[he,Cost,Cost]
    have hm:(a*(2*(2:Int)^k)+q)%2=q%2:=by
      rw[show a*(2*(2:Int)^k)=2*(a*(2:Int)^k) by ring];omega
    have hd:(a*(2*(2:Int)^k)+q)/2=a*(2:Int)^k+q/2:=by
      rw[show a*(2*(2:Int)^k)=2*(a*(2:Int)^k) by ring];omega
    rw[hm,hd,ih];ring

theorem cost_leading (k:Nat) (a q:Int) (ha:0≤a ∧ a<2) (hq:0≤q ∧ q<(2:Int)^k):
    Cost (k+1) (a*(2:Int)^k+q)=a+Cost k q:=by
  induction k generalizing q with
  | zero=>have hq0:q=0:=by norm_num only[_root_.pow_zero] at hq;omega
          subst q;simp only[Cost,_root_.pow_zero,Int.mul_one,Int.add_zero];omega
  | succ k ih=>
    have he:(2:Int)^(k+1)=2*(2:Int)^k:=by rw[_root_.pow_succ];ring
    rw[he] at hq ⊢
    change (a*(2*(2:Int)^k)+q)%2+Cost (k+1) ((a*(2*(2:Int)^k)+q)/2)=a+(q%2+Cost k (q/2))
    have hm:(a*(2*(2:Int)^k)+q)%2=q%2:=by
      rw[show a*(2*(2:Int)^k)=2*(a*(2:Int)^k) by ring];omega
    have hd:(a*(2*(2:Int)^k)+q)/2=a*(2:Int)^k+q/2:=by
      rw[show a*(2*(2:Int)^k)=2*(a*(2:Int)^k) by ring];omega
    rw[hm,hd,ih (q/2) (by omega)];ring

def RemainderSum (k:Nat) (start modulus:Int):Int:=
  ((Zrange_aux 0 k).map (fun i=>DyadicResidue start modulus i)).sum

theorem remainder_sum_eq (k:Nat) (n m:Int):RemainderSum k n m=(Zmap_range (fun i=>DyadicResidue n m i) k).sum:=by
  simp only[RemainderSum,Zmap_range,Zrange,Int.sub_zero,Int.toNat_natCast]

theorem residue_succ (n m i:Int) (hi:0≤i):DyadicResidue n m (i+1)=(2*DyadicResidue n m i)%m:=by
  unfold DyadicResidue
  rw[pow_succ i hi]
  rw[Int.mul_assoc,Int.mul_emod 2 (Z.pow 2 i*n) m,Int.mul_emod 2 ((Z.pow 2 i*n)%m) m,Int.emod_emod]

theorem residue_shift (n m i:Int) (hi:0≤i):DyadicResidue n m (i+1)=DyadicResidue ((2*n)%m) m i:=by
  unfold DyadicResidue
  rw[pow_succ i hi]
  have he:2*Z.pow 2 i*n=Z.pow 2 i*(2*n):=by ring
  rw[he,Int.mul_emod (Z.pow 2 i) (2*n) m,Int.mul_emod (Z.pow 2 i) ((2*n)%m) m,Int.emod_emod]

theorem range_aux_shift (lo:Int) (k:Nat):Zrange_aux (lo+1) k=(Zrange_aux lo k).map (fun i=>i+1):=by
  induction k generalizing lo with
  | zero=>rfl
  | succ k ih=>rw[Zrange_aux,Zrange_aux,List.map_cons,ih]

theorem remainder_sum_step (k:Nat) (n m:Int) (hn:0≤n ∧ n<m):
    RemainderSum (k+1) n m=n+RemainderSum k ((2*n)%m) m:=by
  unfold RemainderSum
  rw[Zrange_aux,List.map_cons,List.sum_cons]
  have hz:DyadicResidue n m 0=n:=by
    change (1*n)%m=n
    rw[Int.one_mul,Int.emod_eq_of_lt hn.1 hn.2]
  rw[hz]
  have he:Zrange_aux 1 k=(Zrange_aux 0 k).map (fun i=>i+1):=range_aux_shift 0 k
  rw[Int.zero_add,he,List.map_map]
  congr 2
  apply List.map_congr_left
  intro i hi
  exact residue_shift n m i ((In_Zrange_aux k 0 i).mp hi).1

theorem reduced_cost_identity (k:Nat) (n m:Int) (hm:0<m) (hn:0≤n ∧ n<m)
    (hz:DyadicResidue n m k=0):
    RemainderSum k n m=m*Cost k (((2:Int)^k*n)/m)-n:=by
  induction k generalizing n with
  | zero=>
    have hn0:n=0:=by
      change (1*n)%m=0 at hz
      rw[Int.one_mul,Int.emod_eq_of_lt hn.1 hn.2] at hz
      exact hz
    subst n
    simp only[RemainderSum,Zrange_aux,List.map_nil,List.sum_nil,Cost,_root_.pow_zero,Int.mul_zero,Int.zero_ediv,Int.sub_zero]
  | succ k ih=>
    let next:=(2*n)%m
    let carry:=(2*n)/m
    let qnext:=((2:Int)^k*next)/m
    have hnext:0≤next ∧ next<m:=⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hm⟩
    have hnext0:DyadicResidue next m k=0:=by
      have hs:=residue_shift n m (k:Int) (by omega)
      change DyadicResidue n m (k+1)=0 at hz
      rw[←hs];exact hz
    have hi:=ih next hnext hnext0
    rw[remainder_sum_step k n m hn,hi]
    have hc:0≤carry ∧ carry<2:=⟨Int.ediv_nonneg (by omega) (by omega),Int.ediv_lt_of_lt_mul hm (by omega)⟩
    have hnex:next=2*n-carry*m:=by
      have h:=Int.ediv_mul_add_emod (2*n) m
      dsimp only[next,carry];omega
    have hpow:0<(2:Int)^k:=Int.pow_pos (by omega)
    have hqn:0≤qnext ∧ qnext<(2:Int)^k:=by
      exact ⟨Int.ediv_nonneg (mul_nonneg (by omega) hnext.1) (by omega),Int.ediv_lt_of_lt_mul hm (by nlinarith[hnext.2])⟩
    have hquot:((2:Int)^(k+1)*n)/m=carry*(2:Int)^k+qnext:=by
      have he:(2:Int)^(k+1)*n=(2:Int)^k*next+(carry*(2:Int)^k)*m:=by
        rw[_root_.pow_succ,hnex];ring
      rw[he,Int.add_mul_ediv_right _ _ (by omega)]
      dsimp only[qnext];ring
    rw[hquot,cost_leading k carry qnext hc hqn]
    change n+(m*Cost k qnext-next)=m*(carry+Cost k qnext)-n
    nlinarith

theorem full_cost_identity (k:Nat) (n m:Int) (hm:0<m) (hn:0≤n)
    (hz:DyadicResidue (n%m) m k=0):
    RemainderSum k (n%m) m=m*Cost k (((2:Int)^k*n)/m)-n:=by
  have hr:0≤n%m ∧ n%m<m:=⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hm⟩
  rw[reduced_cost_identity k (n%m) m hm hr hz]
  have he:(2:Int)^k*n=(2:Int)^k*(n%m)+((n/m)*(2:Int)^k)*m:=by
    have hnq:=congrArg (fun z=>(2:Int)^k*z) (Int.ediv_mul_add_emod n m)
    nlinarith
  rw[he,Int.add_mul_ediv_right _ _ (by omega)]
  rw[Int.add_comm (((2:Int)^k*(n%m))/m),cost_shift]
  have hnq:=Int.ediv_mul_add_emod n m
  ring_nf
  nlinarith

theorem remainder_sum_snoc (k:Nat) (n m:Int):
    RemainderSum (k+1) n m=RemainderSum k n m+DyadicResidue n m k:=by
  unfold RemainderSum
  rw[Zrange_aux_app k 1 0,List.map_append,List.sum_append]
  simp only[Zrange_aux,Int.zero_add,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.add_zero]
  rfl

theorem residue_zero_later (n m:Int) (k l:Nat) (hkl:k≤l) (hz:DyadicResidue n m k=0):DyadicResidue n m l=0:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hkl
  induction j with
  | zero=>simpa only[Nat.add_zero] using hz
  | succ j ih=>
    have he:((k+(j+1):Nat):Int)=((k+j:Nat):Int)+1:=by omega
    rw[he,residue_succ _ _ _ (by omega),ih (by omega),Int.mul_zero,Int.zero_emod]

theorem complete_sum_extension (n m:Int) (k l:Nat) (hkl:k≤l) (hz:DyadicResidue n m k=0):
    RemainderSum l n m=RemainderSum k n m:=by
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le hkl
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw[show k+(j+1)=k+j+1 by omega,remainder_sum_snoc,residue_zero_later n m k (k+j) (by omega) hz,Int.add_zero,ih (by omega)]

theorem complete_sum_unique (n m:Int) (k l:Nat) (hk:DyadicResidue n m k=0) (hl:DyadicResidue n m l=0):
    RemainderSum k n m=RemainderSum l n m:=by
  rcases le_total k l with h|h
  · exact (complete_sum_extension n m k l h hk).symm
  · exact complete_sum_extension n m l k h hl

theorem residue_reduce (n m i:Int):DyadicResidue (n%m) m i=DyadicResidue n m i:=by
  unfold DyadicResidue
  rw[Int.mul_emod (Z.pow 2 i) (n%m) m,Int.emod_emod,←Int.mul_emod]

theorem completed_minimum (n m total:Int) (hn:0<n) (hm:0<m)
    (hp:DyadicRemainderPrefix (n%m) m 0 total):Spec n m total:=by
  obtain ⟨k,hk,hzero,hsum⟩:=hp
  obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le hk
  have hz:DyadicResidue (n%m) m k=0:=hzero.symm
  have hc:=full_cost_identity k n m hm (by omega) hz
  rw[remainder_sum_eq] at hc
  have ht:total=m*Cost k (((2:Int)^k*n)/m)-n:=hsum.trans hc
  have hmass:n*(2:Int)^k=m*(((2:Int)^k*n)/m):=by
    have hz':((2:Int)^k*n)%m=0:=by
      rw[residue_reduce] at hz
      exact hz
    have hh:=Int.mul_ediv_add_emod ((2:Int)^k*n) m
    nlinarith
  have hw:0≤((2:Int)^k*n)/m:=Int.ediv_nonneg (mul_nonneg (le_of_lt (Int.pow_pos (by omega))) (by omega)) (by omega)
  obtain ⟨hpos,hach⟩:=equal_division_exists n m k _ (by omega) hm hw hmass
  left
  refine ⟨total,⟨?_,?_⟩,rfl⟩
  · rw[ht];exact ⟨hpos,hach⟩
  · intro cuts ⟨hcuts,hach⟩
    obtain ⟨d,w,hd,hw,he,hlo⟩:=achievable_mass_lower n m cuts hn hm hcuts hach
    obtain ⟨d,rfl⟩:=Int.eq_ofNat_of_zero_le hd
    change n*(2:Int)^d=m*w at he
    have hdz:DyadicResidue (n%m) m d=0:=by
      rw[residue_reduce]
      change ((2:Int)^d*n)%m=0
      have hh:(2:Int)^d*n=m*w:=by nlinarith[he]
      rw[hh,Int.mul_emod_right]
    have hwq:((2:Int)^d*n)/m=w:=by
      have hh:(2:Int)^d*n=w*m:=by nlinarith[he]
      rw[hh,Int.mul_ediv_cancel _ (by omega)]
    have heq:=complete_sum_unique (n%m) m k d hz hdz
    rw[remainder_sum_eq k,←hsum,full_cost_identity d n m hm (by omega) hdz,hwq] at heq
    simp only[Int.toNat_natCast] at hlo
    change total≤cuts
    omega

theorem achievable_denominator (n m cuts:Int) (hn:0<n) (hm:0<m) (hc:0≤cuts)
    (ha:AchievableAppleDivision n m cuts):PowerOfTwo (m/GcdValue n m):=by
  obtain ⟨d,w,hd,hw,he,hlo⟩:=achievable_mass_lower n m cuts hn hm hc ha
  obtain ⟨d,rfl⟩:=Int.eq_ofNat_of_zero_le hd
  have hg:=gcd_positive n m hn
  let g:=GcdValue n m
  have hgm:g∣m:=Int.gcd_dvd_right n m
  have hmf:(m/g)*g=m:=Int.ediv_mul_cancel hgm
  have hmquot:0<m/g:=by
    have hq:=quotient_bounds n m hn hm
    have heq:Z.quot m (GcdValue n m)=m/g:=Int.tdiv_eq_ediv_of_nonneg (by omega)
    rw[heq] at hq;omega
  have hdiv:m∣n*(2:Int)^d:=⟨w,he⟩
  have hgdiv:m∣g*(2:Int)^d:=by
    have hh: m∣(Int.gcd m n:Int)*(2:Int)^d:=Int.dvd_gcd_mul_iff_dvd_mul.mpr hdiv
    simpa only[Int.gcd_comm m n] using hh
  obtain ⟨v,hv⟩:=hgdiv
  have hddiv:m/g∣(2:Int)^d:=by
    refine ⟨v,?_⟩
    apply mul_left_cancel₀ (show g≠0 from ne_of_gt hg)
    calc
      g*(2:Int)^d=m*v:=hv
      _=((m/g)*g)*v:=congrArg (fun z=>z*v) hmf.symm
      _=g*((m/g)*v):=by ring
  have hncast:(((m/g).toNat:Nat):Int)=m/g:=Int.toNat_of_nonneg (by omega)
  have hnat:(m/g).toNat∣(2:Nat)^d:=by
    have hh:(((m/g).toNat:Nat):Int)∣(2:Int)^d:=by rw[hncast];exact hddiv
    exact_mod_cast hh
  obtain ⟨e,hle,he⟩:=(Nat.dvd_prime_pow Nat.prime_two).mp hnat
  refine ⟨e,by omega,?_⟩
  rw[pow_nat,←hncast,he]
  norm_cast

theorem impossible_result (n m d:Int) (hn:0<n) (hm:0<m)
    (hd:d=Z.quot m (GcdValue n m)) (hland:Z.land d (d-1)≠0):Spec n m (-1):=by
  right
  refine ⟨rfl,?_⟩
  intro cuts ⟨hc,ha⟩
  have hp:=achievable_denominator n m cuts hn hm hc ha
  have he:Z.quot m (GcdValue n m)=m/GcdValue n m:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  apply hland
  rw[hd,he]
  exact power_and_pred _ hp

theorem prefix_init (n m:Int) (hn:0≤n ∧ n<m):DyadicRemainderPrefix n m n 0:=by
  refine ⟨0,by omega,?_,rfl⟩
  change n=(1*n)%m
  rw[Int.one_mul,Int.emod_eq_of_lt hn.1 hn.2]

theorem prefix_step (n m cur total:Int) (hp:DyadicRemainderPrefix n m cur total):
    DyadicRemainderPrefix n m ((2*cur)%m) (total+cur):=by
  obtain ⟨k,hk,hcur,ht⟩:=hp
  obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le hk
  refine ⟨(k:Int)+1,by omega,?_,?_⟩
  · rw[residue_succ _ _ _ (by omega),←hcur]
  · have hs:=remainder_sum_snoc k n m
    rw[remainder_sum_eq,remainder_sum_eq,←ht,←hcur] at hs
    exact hs.symm

theorem prefix_stage_bound (n m cur total:Int) (hn:0<n) (hm:0<m) (hmmax:m≤1000000000)
    (hp:PowerOfTwo (Z.quot m (GcdValue n m)))
    (hs:DyadicRemainderPrefix (n%m) m cur total) (hc:cur≠0):
    ∃k:Nat,k<30 ∧ cur=DyadicResidue (n%m) m k ∧ total=RemainderSum k (n%m) m:=by
  obtain ⟨k,hk,hcur,ht⟩:=hs
  obtain ⟨k,rfl⟩:=Int.eq_ofNat_of_zero_le hk
  refine ⟨k,?_,hcur,?_⟩
  swap
  · rw[remainder_sum_eq];exact ht
  obtain ⟨e,he,hpow⟩:=hp
  obtain ⟨e,rfl⟩:=Int.eq_ofNat_of_zero_le he
  have hg:=gcd_positive n m hn
  have heq:Z.quot m (GcdValue n m)=m/GcdValue n m:=Int.tdiv_eq_ediv_of_nonneg (by omega)
  rw[heq,pow_nat] at hpow
  have hmfact:m=(2:Int)^e*GcdValue n m:=by
    rw[←hpow];exact (Int.ediv_mul_cancel (Int.gcd_dvd_right n m)).symm
  have hep:(2:Int)^e≤m:=by
    have hpos:0<(2:Int)^e:=Int.pow_pos (by omega)
    nlinarith
  have he30:e<30:=by
    by_contra hh
    have hh:(2:Int)^30≤(2:Int)^e:=_root_.pow_le_pow_right₀ (by omega) (by omega)
    norm_num only[show (2:Int)^30=1073741824 by norm_num] at hh
    omega
  by_contra hk30
  have hek:e≤k:=by omega
  obtain ⟨a,ha⟩:=Z.gcd_divide_l n m
  change n=a*GcdValue n m at ha
  have hfactor:(2:Int)^k=(2:Int)^(k-e)*(2:Int)^e:=by
    rw[←_root_.pow_add];congr 1;omega
  apply hc
  rw[hcur,residue_reduce]
  change ((2:Int)^k*n)%m=0
  have he: (2:Int)^k*n=((2:Int)^(k-e)*a)*m:=by
    calc
      _=((2:Int)^(k-e)*(2:Int)^e)*(a*GcdValue n m):=congrArg₂ (·*·) hfactor ha
      _=((2:Int)^(k-e)*a)*((2:Int)^e*GcdValue n m):=by ring
      _=((2:Int)^(k-e)*a)*m:=congrArg (fun z=>((2:Int)^(k-e)*a)*z) hmfact.symm
  rw[he,Int.mul_emod_left]

theorem remainder_sum_bound (k:Nat) (n m:Int) (hm:0<m):0≤RemainderSum k n m ∧ RemainderSum k n m≤(k:Int)*m:=by
  induction k with
  | zero=>change 0≤0 ∧ 0≤0*m;omega
  | succ k ih=>
    rw[remainder_sum_snoc]
    have hb:0≤DyadicResidue n m k ∧ DyadicResidue n m k<m:=
      ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ hm⟩
    push_cast
    constructor <;> nlinarith

theorem prefix_total_bound (n m cur total:Int) (hn:0<n) (hm:0<m) (hmmax:m≤1000000000)
    (hp:PowerOfTwo (Z.quot m (GcdValue n m)))
    (hs:DyadicRemainderPrefix (n%m) m cur total) (hc:cur≠0):total+cur≤30000000000:=by
  obtain ⟨k,hk,hcur,ht⟩:=prefix_stage_bound n m cur total hn hm hmmax hp hs hc
  have hh:total+cur=RemainderSum (k+1) (n%m) m:=by rw[remainder_sum_snoc,←ht,←hcur]
  rw[hh]
  have hb:=(remainder_sum_bound (k+1) (n%m) m hm).2
  have hk':((k+1:Nat):Int)≤30:=by omega
  nlinarith

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P037_1875C_jellyfish_and_green_apple_lib
