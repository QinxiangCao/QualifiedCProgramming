import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib
open AUXLib
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (append_read append_last slice_read slice_length snoc_decompose)
end Wood
noncomputable local instance (P:Prop) : Decidable P := Classical.propDecidable P

def DecimalRep (x:Int) (d:List Int) : Prop :=
  d≠[] ∧ Znth 0 d 0≠0 ∧ Forall (fun z=>0≤z ∧ z≤9) d ∧ d.foldl (fun a z=>10*a+z) 0=x
noncomputable def DigitDiff (a b:List Int) : Int :=
  SumLib.sum (fun i:Int=>0≤i ∧ i<max (Zlength a) (Zlength b))
    (fun i=>if Znth (i-(max (Zlength a) (Zlength b)-Zlength a)) a 0≠Znth (i-(max (Zlength a) (Zlength b)-Zlength b)) b 0 then 1 else 0)
noncomputable def DigitDiffCount (a b:List Int) : Int :=
  ((Finset.Ico 0 (max (Zlength a) (Zlength b))).filter
    (fun i=>Znth (i-(max (Zlength a) (Zlength b)-Zlength a)) a 0≠Znth (i-(max (Zlength a) (Zlength b)-Zlength b)) b 0)).card
noncomputable def ChangedDigits (x c:Int) : Prop := ∃a b,DecimalRep x a ∧ DecimalRep (x+1) b ∧ c=DigitDiffCount a b
def Pre (_l _r:Int) : Prop := True
noncomputable def Spec (l r out:Int) : Prop := ∃f:Int→Int,(∀x,l≤x ∧ x<r→ ChangedDigits x (f x)) ∧ out=SumLib.sum (fun x:Int=>l≤x ∧ x<r) f
noncomputable def DecimalPlacePrefix (x next total:Int) : Prop := ∃k:Int,(0≤k ∧ k≤10) ∧ next=(10:Int)^k.toNat ∧ total=SumLib.sum (fun d:Int=>0≤d ∧ d<k) (fun d=>x/(10:Int)^d.toNat)
noncomputable def DecimalPrefixTotal (x total:Int) : Prop := ∃next,x<next ∧ DecimalPlacePrefix x next total

def QNat (n:Nat) : Int := if n=0 then 0 else (n:Int)+QNat (n/10)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)
def QTotal (x:Int) : Int := QNat x.toNat

theorem qnat_zero : QNat 0=0 := by rw[QNat,if_pos rfl]
theorem qnat_step (n:Nat) : QNat n=(n:Int)+QNat (n/10) := by
  by_cases hn:n=0
  · subst n;rw[qnat_zero];rfl
  · rw[QNat,if_neg hn]
theorem total_zero : QTotal 0=0 := qnat_zero

theorem total_step (x:Int) (hx:0≤x) : QTotal x=x+QTotal (x/10) := by
  lift x to Nat using hx
  exact qnat_step x

theorem total_small (x:Int) (hx:0≤x ∧ x<10) : QTotal x=x := by
  rw[total_step x hx.1,Int.ediv_eq_zero_of_lt hx.1 hx.2,total_zero,Int.add_zero]

theorem total_append (x d:Int) (hx:0≤x) (hd:0≤d ∧ d<10) : QTotal (10*x+d)=10*x+d+QTotal x := by
  rw[total_step (10*x+d) (by omega),show (10*x+d)/10=x by omega]

inductive Canon : Int→List Int→Prop where
  | digit (d:Int) (hlo:1≤d) (hhi:d≤9) : Canon d [d]
  | snoc (v:Int) (xs:List Int) (d:Int) (h:Canon v xs) (hd:0≤d ∧ d≤9) : Canon (10*v+d) (xs++[d])

theorem canon_positive (v:Int) (xs:List Int) (h:Canon v xs) : 1≤v := by
  induction h with
  | digit d hlo hhi => exact hlo
  | snoc v xs d h hd ih => omega

theorem canon_rep (v:Int) (xs:List Int) (h:Canon v xs) : DecimalRep v xs := by
  induction h with
  | digit d hlo hhi => exact ⟨List.cons_ne_nil _ _,by change d≠0;omega,Forall.cons ⟨by omega,hhi⟩ Forall.nil,by change 10*0+d=d;omega⟩
  | snoc v xs d h hd ih =>
    have hlen:0<Zlength xs := by cases xs with | nil => exact False.elim (ih.1 rfl) | cons x xs => rw[Zlength_cons];have :=Zlength_nonneg xs;omega
    refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),?_,?_,?_⟩
    · rw[Wood.append_read xs [d] 0 0 ⟨by omega,hlen⟩];exact ih.2.1
    · apply Forall.iff_forall_mem.mpr
      intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact Forall.iff_forall_mem.mp ih.2.2.1 x hx
      · have he:=List.mem_singleton.mp hx;rw[he];exact hd
    · rw[List.foldl_append]
      change 10*xs.foldl (fun a z=>10*a+z) 0+d=10*v+d
      rw[ih.2.2.2]

theorem canon_exists (x:Int) (hx:1≤x) : ∃xs,Canon x xs := by
  lift x to Nat using (by omega : 0≤x)
  induction x using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall:n<10
    · exact ⟨[(n:Int)],Canon.digit _ hx (by omega)⟩
    · have hq:0<n/10 := by omega
      obtain ⟨xs,hs⟩:=ih (n/10) (Nat.div_lt_self (by omega) (by omega)) (by omega)
      have hd:0≤(n%10:Int) ∧ (n%10:Int)≤9 := by have :=Nat.mod_lt n (by omega : 0<10);omega
      have he:10*((n/10:Nat):Int)+(n%10:Int)=(n:Int) := by omega
      have hnew:=Canon.snoc _ _ _ hs hd
      rw[he] at hnew
      exact ⟨_,hnew⟩

theorem diff_card (a b:List Int) : DigitDiff a b=DigitDiffCount a b := by
  unfold DigitDiff DigitDiffCount
  rw[SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.range_finset_sum]
  exact Finset.sum_boole _ _

theorem diff_refl (a:List Int) : DigitDiff a a=0 := by
  unfold DigitDiff
  apply SumLib.sum_Z_range_eq_zero
  intro i hi
  exact if_neg (not_not_intro rfl)

theorem diff_single (a b:Int) (hne:a≠b) : DigitDiff [a] [b]=1 := by
  unfold DigitDiff
  change SumLib.sum (fun i:Int=>0≤i ∧ i<1) (fun i=>if Znth (i-(1-1)) [a] 0≠Znth (i-(1-1)) [b] 0 then 1 else 0)=1
  change (if a≠b then (1:Int) else 0)+0=1
  rw[if_pos hne]
  omega

theorem diff_nine : DigitDiff [9] [1,0]=2 := by
  unfold DigitDiff
  change SumLib.sum (fun i:Int=>0≤i ∧ i<2) (fun i=>if Znth (i-(2-1)) [9] 0≠Znth (i-(2-2)) [1,0] 0 then 1 else 0)=2
  change (if (9:Int)≠1 then (1:Int) else 0)+((if (9:Int)≠0 then (1:Int) else 0)+0)=2
  norm_num

theorem append_before (xs ys:List Int) (i:Int) (hx:xs≠[]) (hi:i<Zlength xs) : Znth i (xs++ys) 0=Znth i xs 0 := by
  by_cases hn:0≤i
  · exact Wood.append_read xs ys 0 i ⟨hn,hi⟩
  · have he:i.toNat=0 := by omega
    unfold Znth
    rw[he]
    cases xs with
    | nil => exact False.elim (hx rfl)
    | cons x xs => rfl

theorem diff_append (a b:List Int) (c d:Int) (ha:a≠[]) (hb:b≠[]) :
    DigitDiff (a++[c]) (b++[d])=DigitDiff a b+(if c≠d then 1 else 0) := by
  have hla:Zlength (a++[c])=Zlength a+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];rfl
  have hlb:Zlength (b++[d])=Zlength b+1 := by rw[Zlength_app,Zlength_cons,Zlength_nil];rfl
  have hmax:max (Zlength a+1) (Zlength b+1)=max (Zlength a) (Zlength b)+1 := by omega
  unfold DigitDiff
  rw[hla,hlb,hmax,SumLib.sum_Z_range_extend_right 0 (max (Zlength a) (Zlength b)) _ (by have :=Zlength_nonneg a;omega)]
  apply congrArg₂ (fun x y:Int=>x+y)
  · apply SumLib.sum_Z_range_ext
    intro i hi
    rw[show i-(max (Zlength a) (Zlength b)+1-(Zlength a+1))=i-(max (Zlength a) (Zlength b)-Zlength a) by omega,
       show i-(max (Zlength a) (Zlength b)+1-(Zlength b+1))=i-(max (Zlength a) (Zlength b)-Zlength b) by omega,
       append_before a [c] _ ha (by omega),append_before b [d] _ hb (by omega)]
  · rw[show max (Zlength a) (Zlength b)-(max (Zlength a) (Zlength b)+1-(Zlength a+1))=Zlength a by omega,
       show max (Zlength a) (Zlength b)-(max (Zlength a) (Zlength b)+1-(Zlength b+1))=Zlength b by omega,
       Wood.append_last,Wood.append_last]

theorem canon_increment (v:Int) (xs:List Int) (h:Canon v xs) :
    ∃ys,Canon (v+1) ys ∧ DigitDiff xs ys=QTotal (v+1)-QTotal v := by
  induction h with
  | digit d hlo hhi =>
    by_cases he:d=9
    · subst d
      refine ⟨[1,0],by convert Canon.snoc 1 [1] 0 (Canon.digit 1 (by omega) (by omega)) ⟨by omega,by omega⟩ using 1,?_⟩
      rw[diff_nine]
      have h1:=total_small 1 (by omega)
      have h9:=total_small 9 (by omega)
      have h10:=total_append 1 0 (by omega) (by omega)
      norm_num only at h10
      rw[h1] at h10
      change 2=QTotal 10-QTotal 9
      omega
    · refine ⟨[d+1],Canon.digit _ (by omega) (by omega),?_⟩
      rw[diff_single d (d+1) (by omega),total_small d (by omega),total_small (d+1) (by omega)]
      omega
  | snoc v xs d h hd ih =>
    have hv:=canon_positive v xs h
    have hx:xs≠[] := (canon_rep v xs h).1
    by_cases he:d=9
    · subst d
      obtain ⟨ys,hys,hdiff⟩:=ih
      have hy:ys≠[] := (canon_rep (v+1) ys hys).1
      have hnew:=Canon.snoc (v+1) ys 0 hys ⟨by omega,by omega⟩
      have hvalue:10*(v+1)+0=10*v+9+1 := by ring
      rw[hvalue] at hnew
      refine ⟨ys++[0],hnew,?_⟩
      rw[diff_append xs ys 9 0 hx hy,if_pos (by omega : (9:Int)≠0),hdiff,←hvalue,total_append (v+1) 0 (by omega) (by omega),total_append v 9 (by omega) (by omega)]
      ring
    · refine ⟨xs++[d+1],?_,?_⟩
      · have hnew:=Canon.snoc v xs (d+1) h (by omega)
        have hvalue:10*v+(d+1)=10*v+d+1 := by ring
        rw[hvalue] at hnew
        exact hnew
      · have hvalue:10*v+d+1=10*v+(d+1) := by ring
        rw[diff_append xs xs d (d+1) hx hx,diff_refl,if_pos (by omega : d≠d+1),hvalue,total_append v (d+1) (by omega) (by omega),total_append v d (by omega) (by omega)]
        ring

theorem changed_delta (x:Int) (hx:1≤x) : ChangedDigits x (QTotal (x+1)-QTotal x) := by
  obtain ⟨xs,hxrep⟩:=canon_exists x hx
  obtain ⟨ys,hyrep,hdiff⟩:=canon_increment x xs hxrep
  exact ⟨xs,ys,canon_rep x xs hxrep,canon_rep (x+1) ys hyrep,hdiff.symm.trans (diff_card xs ys)⟩

theorem telescope (f:Int→Int) (lo hi:Int) (h:lo≤hi) :
    SumLib.sum (fun x:Int=>lo≤x ∧ x<hi) (fun x=>f (x+1)-f x)=f hi-f lo := by
  have he:hi=lo+(hi-lo).toNat := by omega
  rw[he]
  generalize (hi-lo).toNat=n
  induction n with
  | zero =>
    rw[Int.natCast_zero,Int.add_zero,SumLib.sum_Z_range_empty lo lo _ (le_refl _)]
    omega
  | succ n ih =>
    rw[Nat.cast_succ,show lo+((n:Int)+1)=lo+n+1 by omega,SumLib.sum_Z_range_extend_right lo (lo+n) _ (by omega),ih]
    ring

theorem interval_spec (l r:Int) (hl:1≤l) (hr:l≤r) : Spec l r (QTotal r-QTotal l) :=
  ⟨fun x=>QTotal (x+1)-QTotal x,(fun x hx=>changed_delta x (by omega)),(telescope QTotal l r hr).symm⟩

def QuotSum (x:Int) : Nat→Int
  | 0 => 0
  | k+1 => QuotSum x k+x/(10:Int)^k

theorem quotient_sum_range (x:Int) (k:Nat) :
    SumLib.sum (fun d:Int=>0≤d ∧ d<(k:Int)) (fun d=>x/(10:Int)^d.toNat)=QuotSum x k := by
  induction k with
  | zero => exact SumLib.sum_Z_range_empty 0 0 _ (le_refl _)
  | succ k ih =>
    rw[Nat.cast_succ,SumLib.sum_Z_range_extend_right 0 (k:Int) _ (by omega),ih,Int.toNat_natCast]
    rfl

theorem quotient_sum_shift (x:Int) (k:Nat) : QuotSum x (k+1)=x+QuotSum (x/10) k := by
  induction k with
  | zero => simp only[QuotSum,pow_zero,Int.ediv_one,Int.zero_add,Int.add_zero]
  | succ k ih =>
    rw[QuotSum,ih,QuotSum,Int.ediv_ediv (by omega : (0:Int)≤10),pow_succ,Int.mul_comm 10 ((10:Int)^k)]
    ring

theorem total_horizon (x:Int) (k:Nat) (hx:0≤x) (hk:x<(10:Int)^k) : QTotal x=QuotSum x k := by
  induction k generalizing x with
  | zero =>
    have he:x=0 := by rw[pow_zero] at hk;omega
    rw[he,total_zero];rfl
  | succ k ih =>
    rw[total_step x hx,quotient_sum_shift]
    congr 1
    apply ih (x/10) (Int.ediv_nonneg hx (by omega))
    apply (Int.ediv_lt_iff_lt_mul (by omega : (0:Int)<10)).mpr
    rw[←pow_succ]
    exact hk

theorem quotient_sum_mono_x (x y:Int) (k:Nat) (hxy:x≤y) : QuotSum x k≤QuotSum y k := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have hh:=Int.ediv_le_ediv (by positivity : (0:Int)<10^k) hxy
    change QuotSum x k+x/10^k≤QuotSum y k+y/10^k
    omega

theorem quotient_sum_mono_k (x:Int) (hx:0≤x) (k j:Nat) (hkj:k≤j) : QuotSum x k≤QuotSum x j := by
  induction j,hkj using Nat.le_induction with
  | base => exact le_refl _
  | succ j hj ih =>
    have hh:=Int.ediv_nonneg hx (by positivity : (0:Int)≤10^j)
    change QuotSum x k≤QuotSum x j+x/10^j
    omega

theorem quotient_sum_bound (x:Int) (k:Nat) (hx:0≤x ∧ x≤1000000000) (hk:k≤10) : QuotSum x k≤1111111111 := by
  have h1:=quotient_sum_mono_k x hx.1 k 10 hk
  have h2:=quotient_sum_mono_x x 1000000000 10 hx.2
  have he:QuotSum 1000000000 10=1111111111 := by norm_num[QuotSum]
  omega

theorem prefix_initial (x:Int) : DecimalPlacePrefix x 1 0 := by
  refine ⟨0,⟨by omega,by omega⟩,rfl,?_⟩
  exact (SumLib.sum_Z_range_empty 0 0 _ (le_refl _)).symm

theorem prefix_step (x p total:Int) (hx:1≤x ∧ x≤1000000000) (hp:1≤p ∧ p≤x)
    (hs:DecimalPlacePrefix x p total) : DecimalPlacePrefix x (p*10) (total+x/p) ∧ total+x/p≤1111111111 := by
  rcases hs with ⟨k,hk,hpwr,ht⟩
  have hlt:k<10 := by
    by_contra hbad
    have he:k=10 := by omega
    rw[he] at hpwr
    change p=10000000000 at hpwr
    omega
  have he:(k+1).toNat=k.toNat+1 := by omega
  have hsum:total+x/p=SumLib.sum (fun d:Int=>0≤d ∧ d<k+1) (fun d=>x/(10:Int)^d.toNat) := by
    rw[SumLib.sum_Z_range_extend_right 0 k _ hk.1,←ht,←hpwr]
  constructor
  · refine ⟨k+1,⟨by omega,by omega⟩,?_,hsum⟩
    rw[he,pow_succ,←hpwr]
  · have hcast:((k+1).toNat:Int)=k+1 := by omega
    rw[hsum,←hcast,quotient_sum_range]
    exact quotient_sum_bound x (k+1).toNat ⟨by omega,hx.2⟩ (by omega)

theorem prefix_total (x total:Int) (hx:0≤x) (hs:DecimalPrefixTotal x total) : total=QTotal x := by
  rcases hs with ⟨next,hnext,k,hk,hpwr,ht⟩
  have he:(k.toNat:Int)=k := by omega
  rw[ht,←he,quotient_sum_range]
  exact (total_horizon x k.toNat hx (by omega)).symm

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P041_1538F_interesting_function_lib
