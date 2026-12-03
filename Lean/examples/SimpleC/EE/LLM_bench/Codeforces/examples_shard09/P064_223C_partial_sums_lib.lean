import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Init.Data.Int.Bitwise.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum.Prime
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib
open AUXLib
open scoped BigOperators
noncomputable local instance (P:Prop) : Decidable P:=Classical.propDecidable P
def modulus:Int:=1000000007
noncomputable def RangeSum (lo hi:Int) (f:Int → Int):Int:=SumLib.sum (fun i=> lo ≤ i ∧ i < hi) f
noncomputable def PrefixStep (a b:List Int):Prop:=Zlength b=Zlength a ∧
  ∀i,0 ≤ i ∧ i < Zlength a →  Znth i b 0=RangeSum 0 (i+1) (fun j=> Znth j a 0)%modulus
noncomputable def IteratePrefix (a b:List Int) (k:Int):Prop:=
  ∃st:List (List Int),Zlength st=k+1 ∧ Znth 0 st []=a ∧ Znth k st []=b ∧
    ∀i,0 ≤ i ∧ i < k → PrefixStep (Znth i st []) (Znth (i+1) st [])
noncomputable def Spec (k:Int) (a out:List Int):Prop:=IteratePrefix a out k
def Pre (_:Int) (_:List Int):Prop:=True
def ModPower (base exponent result:Int):Prop:=result=Z.pow base exponent%modulus
def PowerLoopState (original_base original_exponent accumulator current_base remaining_exponent:Int):Prop:=
  (accumulator*Z.pow current_base remaining_exponent)%modulus=Z.pow original_base original_exponent%modulus
def IdentityPrefix (values written:List Int):Prop:=∀i,0 ≤ i ∧ i < Zlength written → Znth i written 0=Znth i values 0
def CoefficientPrefix (k:Int) (coefficients:List Int):Prop:=
  (0 < Zlength coefficients → Znth 0 coefficients 0=1) ∧
  ∀d,1 ≤ d ∧ d < Zlength coefficients →  Znth d coefficients 0=
    (((Znth (d-1) coefficients 0%modulus)*((k-1+d)%modulus))%modulus*(Z.pow d 1000000005%modulus))%modulus
noncomputable def ConvolutionPrefix (values coefficients written:List Int):Prop:=
  ∀i,0 ≤ i ∧ i < Zlength written →  Znth i written 0=
    RangeSum 0 (i+1) (fun j=> Znth (i-j) coefficients 0*(Znth j values 0%modulus))%modulus
noncomputable def ConvolutionAccumulator (values coefficients:List Int) (output_index scanned accumulator:Int):Prop:=
  accumulator=RangeSum 0 scanned (fun j=> Znth (output_index-j) coefficients 0*(Znth j values 0%modulus))%modulus

theorem modulus_prime : Nat.Prime 1000000007 := by norm_num
local instance : Fact (Nat.Prime 1000000007):=⟨modulus_prime⟩

theorem mod_bounds (x:Int) : 0 ≤ x%modulus ∧ x%modulus < modulus :=
  ⟨Int.emod_nonneg x (by decide),Int.emod_lt_of_pos x (by decide)⟩

theorem pow_as_nat (x e:Int) (he:0 ≤ e) : Z.pow x e=x^e.toNat := by
  cases e with
  | ofNat e =>  rfl
  | negSucc e =>  omega

theorem range_zero (f:Int → Int):RangeSum 0 0 f=0 := SumLib.sum_Z_range_empty 0 0 f (le_refl _)

theorem range_step (f:Int → Int) (i:Int) (hi:0 ≤ i):RangeSum 0 (i+1) f=RangeSum 0 i f+f i :=
  SumLib.sum_Z_range_extend_right 0 i f hi

def Kernel (k d:Nat):Int:=(Nat.multichoose k d:Int)
noncomputable def Conv (k i:Nat) (v:Nat → Int):Int:=∑j∈Finset.range (i+1),Kernel k (i-j)*v j

theorem kernel_zero_right (k:Nat):Kernel k 0=1 := by
  unfold Kernel
  rw[Nat.multichoose_zero_right]
  rfl

theorem kernel_zero_succ (d:Nat):Kernel 0 (d+1)=0 := by
  unfold Kernel
  rw[Nat.multichoose_zero_succ]
  rfl

theorem kernel_pascal (k d:Nat):Kernel (k+1) (d+1)=Kernel k (d+1)+Kernel (k+1) d := by
  unfold Kernel
  rw[Nat.multichoose_succ_succ,Int.natCast_add]

theorem kernel_sum (k d:Nat):Kernel (k+1) d=∑j∈Finset.range (d+1),Kernel k j := by
  induction d with
  | zero =>  rw[Finset.sum_range_one,kernel_zero_right,kernel_zero_right]
  | succ d ih =>  rw[kernel_pascal,Finset.sum_range_succ,←ih,Int.add_comm]

theorem kernel_mul (k d:Nat) (hk:0 < k):Kernel k (d+1)*(d+1:Int)=Kernel k d*(k+d:Int) := by
  obtain ⟨r,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:k≠0)
  unfold Kernel
  rw[Nat.multichoose_eq,Nat.multichoose_eq]
  have hnat:=Nat.succ_mul_choose_eq (r+d) d
  have he1:r+1+(d+1)-1=r+d+1:=by omega
  have he2:r+1+d-1=r+d:=by omega
  rw[he1,he2]
  have hh : (r+d+1).choose (d+1)*(d+1)=(r+d).choose d*(r+1+d) := by
    simpa only[Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hnat.symm.trans (Nat.mul_comm _ _)
  exact_mod_cast hh

theorem conv_zero (k:Nat) (v:Nat → Int):Conv k 0 v=v 0 := by
  unfold Conv
  rw[Finset.sum_range_one,Nat.sub_self,kernel_zero_right,Int.one_mul]

theorem conv_zero_iterations (i:Nat) (v:Nat → Int):Conv 0 i v=v i := by
  unfold Conv
  rw[Finset.sum_range_succ]
  have hz:(∑j∈Finset.range i,Kernel 0 (i-j)*v j)=0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hj':j < i:=Finset.mem_range.mp hj
    obtain ⟨d,hd⟩:=Nat.exists_eq_succ_of_ne_zero (by omega:i-j≠0)
    rw[hd,kernel_zero_succ,Int.zero_mul]
  rw[hz,Nat.sub_self,kernel_zero_right,Int.one_mul,Int.zero_add]

theorem conv_successor (k i:Nat) (v:Nat → Int):Conv (k+1) (i+1) v=Conv (k+1) i v+Conv k (i+1) v := by
  unfold Conv
  rw[Finset.sum_range_succ (f:=fun j=> Kernel (k+1) (i+1-j)*v j)]
  have he:(∑j∈Finset.range (i+1),Kernel (k+1) (i+1-j)*v j)=
      (∑j∈Finset.range (i+1),Kernel k (i+1-j)*v j)+(∑j∈Finset.range (i+1),Kernel (k+1) (i-j)*v j) := by
    rw[←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hj':j ≤ i:=by have hh:=Finset.mem_range.mp hj;omega
    rw[show i+1-j=(i-j)+1 by omega,kernel_pascal,Int.add_mul]
  rw[he,Finset.sum_range_succ (f:=fun j=> Kernel k (i+1-j)*v j) (n:=i+1)]
  rw[Nat.sub_self,kernel_zero_right,kernel_zero_right]
  ring

theorem conv_prefix (k i:Nat) (v:Nat → Int):Conv (k+1) i v=∑j∈Finset.range (i+1),Conv k j v := by
  induction i with
  | zero =>  rw[Finset.sum_range_one,conv_zero,conv_zero]
  | succ i ih =>  rw[conv_successor,ih,Finset.sum_range_succ (n:=i+1)]

abbrev F := ZMod 1000000007

theorem cast_mod (x:Int):((x%modulus:Int):F)=(x:F) := ZMod.intCast_mod x 1000000007

theorem cast_pow (x e:Int) (he:0 ≤ e):((Z.pow x e:Int):F)=(x:F)^e.toNat := by
  rw[pow_as_nat x e he,Int.cast_pow]

theorem cast_mod_eq (x y:Int): (x:F)=(y:F) ↔ x%modulus=y%modulus :=
  ZMod.intCast_eq_intCast_iff' x y 1000000007

theorem inverse_mul (d:Int) (hd:1 ≤ d ∧ d < 1000000007):
    ((Z.pow d 1000000005%modulus)*d)%modulus=1 := by
  have hz:(d:F)≠0 := by
    intro h
    have hh: d%modulus=0%modulus := (cast_mod_eq d 0).mp (by simpa only[Int.cast_zero] using h)
    change d%1000000007=0 at hh
    rw[Int.emod_eq_of_lt (by omega) hd.2] at hh
    omega
  have hu:=pow_card_eq_one (x:=Units.mk0 (d:F) hz)
  have hcard:Fintype.card Fˣ=1000000006 := by
    rw[Fintype.card_units,ZMod.card]
  rw[hcard] at hu
  have hp:(d:F)^1000000006=1 := by
    simpa only[Units.val_pow_eq_pow_val,Units.val_mk0,Units.val_one] using congrArg Units.val hu
  have hc:(((Z.pow d 1000000005%modulus)*d:Int):F)=(1:F) := by
    rw[Int.cast_mul,cast_mod,cast_pow d 1000000005 (by omega)]
    change (d:F)^1000000005*(d:F)=1
    rw[←pow_succ]
    exact hp
  have he:((Z.pow d 1000000005%modulus)*d)%modulus=(1:Int)%modulus :=
    (cast_mod_eq _ 1).mp (by simpa only[Int.cast_one] using hc)
  exact he

theorem coefficient_kernel_step (k d:Int) (hk:1 ≤ k) (hd:1 ≤ d ∧ d < 1000000007):
    (((Kernel k.toNat (d-1).toNat%modulus)*((k-1+d)%modulus))%modulus*
      (Z.pow d 1000000005%modulus))%modulus=Kernel k.toNat d.toNat%modulus := by
  have he:d.toNat=(d-1).toNat+1:=by omega
  have hm:=kernel_mul k.toNat (d-1).toNat (by omega)
  have hdcast:((d-1).toNat: Int)+1=d:=by omega
  have hkcast:(k.toNat:Int)+((d-1).toNat:Int)=k-1+d:=by omega
  rw[←he,hdcast,hkcast] at hm
  apply (cast_mod_eq _ _).mp
  simp only[Int.cast_mul,cast_mod]
  have hm':=congrArg (fun z:Int=> (z:F)) hm
  simp only[Int.cast_mul] at hm'
  rw[←hm']
  have hinv:= (cast_mod_eq ((Z.pow d 1000000005%modulus)*d) 1).mpr (inverse_mul d hd)
  simp only[Int.cast_mul,Int.cast_one,cast_mod] at hinv
  rw[mul_assoc,mul_comm (d:F),hinv,mul_one]

theorem power_initial (base e:Int) (he:0 ≤ e):PowerLoopState base e 1 (base%modulus) e := by
  unfold PowerLoopState
  apply (cast_mod_eq _ _).mp
  rw[Int.cast_mul,Int.cast_one,one_mul,cast_pow _ e he,cast_mod,cast_pow base e he]

theorem pow_even (base q:Int) (hq:0 ≤ q):Z.pow base (2*q)=Z.pow (base*base) q := by
  rw[pow_as_nat base (2*q) (by omega),pow_as_nat (base*base) q hq]
  rw[show (2*q).toNat=2*q.toNat by omega,pow_mul,pow_two]

theorem pow_odd (base q:Int) (hq:0 ≤ q):Z.pow base (2*q+1)=base*Z.pow (base*base) q := by
  rw[pow_as_nat base (2*q+1) (by omega),pow_as_nat (base*base) q hq]
  rw[show (2*q+1).toNat=2*q.toNat+1 by omega,pow_succ,pow_mul,pow_two,mul_comm]

theorem power_even_step (base e acc cur q:Int) (hq:0 ≤ q)
    (hs:PowerLoopState base e acc cur (2*q)) : PowerLoopState base e acc ((cur*cur)%modulus) q := by
  unfold PowerLoopState at *
  rw[pow_even cur q hq] at hs
  have hh: (acc*Z.pow ((cur*cur)%modulus) q)%modulus=(acc*Z.pow (cur*cur) q)%modulus := by
    apply (cast_mod_eq _ _).mp
    rw[Int.cast_mul,Int.cast_mul,cast_pow _ q hq,cast_mod,cast_pow _ q hq]
  exact hh.trans hs

theorem power_odd_step (base e acc cur q:Int) (hq:0 ≤ q)
    (hs:PowerLoopState base e acc cur (2*q+1)) : PowerLoopState base e ((acc*cur)%modulus) ((cur*cur)%modulus) q := by
  unfold PowerLoopState at *
  rw[pow_odd cur q hq] at hs
  have hh: (((acc*cur)%modulus)*Z.pow ((cur*cur)%modulus) q)%modulus=(acc*(cur*Z.pow (cur*cur) q))%modulus := by
    apply (cast_mod_eq _ _).mp
    simp only[Int.cast_mul,cast_mod,cast_pow _ q hq]
    ring
  exact hh.trans hs

theorem power_final (base e acc cur:Int) (ha:0 ≤ acc ∧ acc < modulus)
    (hs:PowerLoopState base e acc cur 0) : ModPower base e acc := by
  unfold PowerLoopState at hs
  change (acc*1)%modulus=Z.pow base e%modulus at hs
  rw[Int.mul_one,Int.emod_eq_of_lt ha.1 ha.2] at hs
  exact hs

theorem range_nat (n:Nat) (f:Int → Int):RangeSum 0 (n:Int) f=∑j∈Finset.range n,f j := by
  induction n with
  | zero => 
    rw[Finset.sum_range_zero]
    change RangeSum 0 0 f=0
    exact range_zero f
  | succ n ih => 
    rw[show ((n+1:Nat):Int)=(n:Int)+1 by omega,range_step f n (by omega),ih,Finset.sum_range_succ]

noncomputable def Result (k:Nat) (a:List Int):List Int:=
  List.ofFn (fun i:Fin a.length=> Conv k i.val (fun j=> Znth j a 0)%modulus)

theorem result_length (k:Nat) (a:List Int):Zlength (Result k a)=Zlength a := by
  change ((List.ofFn _).length:Int)=(a.length:Int)
  rw[List.length_ofFn]

theorem result_read (k:Nat) (a:List Int) (i:Int) (hi:0 ≤ i ∧ i < Zlength a):
    Znth i (Result k a) 0=Conv k i.toNat (fun j=> Znth j a 0)%modulus := by
  have hn:i.toNat < a.length:=by change 0 ≤ i ∧ i < (a.length:Int) at hi;omega
  unfold Result Znth
  rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];exact hn),List.getElem_ofFn,Option.getD_some]

theorem result_zero (a:List Int) (hb:∀i,0 ≤ i ∧ i < Zlength a → 0 ≤ Znth i a 0 ∧ Znth i a 0 < modulus):Result 0 a=a := by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨result_length 0 a,?_⟩
  intro i hi
  change 0 ≤ i ∧ i < Zlength (Result 0 a) at hi
  rw[result_length] at hi
  change Znth i (Result 0 a) 0=Znth i a 0
  rw[result_read 0 a i hi,conv_zero_iterations,Int.toNat_of_nonneg hi.1]
  exact Int.emod_eq_of_lt (hb i hi).1 (hb i hi).2

theorem result_step (k:Nat) (a:List Int):PrefixStep (Result k a) (Result (k+1) a) := by
  refine ⟨by rw[result_length,result_length],?_⟩
  intro i hi
  rw[result_length] at hi
  rw[result_read (k+1) a i hi,conv_prefix]
  have hn:((i.toNat+1:Nat):Int)=i+1:=by omega
  rw[←hn,range_nat]
  have he:(∑j∈Finset.range (i.toNat+1),Znth (j:Int) (Result k a) 0)=
      ∑j∈Finset.range (i.toNat+1),Conv k j (fun t=> Znth t a 0)%modulus := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj':j < i.toNat+1:=Finset.mem_range.mp hj
    rw[result_read k a j (by omega),Int.toNat_natCast]
  rw[he]
  exact Finset.sum_int_mod _ _ _

theorem result_iterates (k:Nat) (a:List Int)
    (hb:∀i,0 ≤ i ∧ i < Zlength a → 0 ≤ Znth i a 0 ∧ Znth i a 0 < modulus):IteratePrefix a (Result k a) k := by
  let st:=List.ofFn (fun j:Fin (k+1)=> Result j.val a)
  have hlen:Zlength st=(k:Int)+1:=by
    change ((List.ofFn _).length:Int)=(k:Int)+1
    rw[List.length_ofFn]
    omega
  have hread:∀i,0 ≤ i ∧ i ≤ (k:Int) → Znth i st []=Result i.toNat a := by
    intro i hi
    unfold st Znth
    rw[List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by rw[List.length_ofFn];omega),List.getElem_ofFn,Option.getD_some]
  refine ⟨st,hlen,?_,?_,?_⟩
  · rw[hread 0 (by omega)]
    exact result_zero a hb
  · rw[hread k (by omega),Int.toNat_natCast]
  · intro i hi
    rw[hread i (by omega),hread (i+1) (by omega),show (i+1).toNat=i.toNat+1 by omega]
    exact result_step i.toNat a

theorem coefficient_read (k:Int) (coefficients:List Int) (hk:1 ≤ k) (hl:Zlength coefficients ≤ 1000000007)
    (hc:CoefficientPrefix k coefficients) (d:Int) (hd:0 ≤ d ∧ d < Zlength coefficients):
    Znth d coefficients 0=Kernel k.toNat d.toNat%modulus := by
  have hnat:∀n:Nat,(n:Int) < Zlength coefficients → Znth (n:Int) coefficients 0=Kernel k.toNat n%modulus := by
    intro n
    induction n with
    | zero => 
      intro hn
      change Znth 0 coefficients 0=Kernel k.toNat 0%modulus
      rw[hc.1 hn,kernel_zero_right]
      rfl
    | succ n ih => 
      intro hn
      have hprev:=ih (by omega)
      have he:=hc.2 ((n:Int)+1) (by omega)
      rw[show (n:Int)+1-1=(n:Int) by omega,hprev] at he
      rw[Int.emod_emod] at he
      have hs:=coefficient_kernel_step k ((n:Int)+1) hk (by omega)
      rw[show (n:Int)+1-1=(n:Int) by omega,Int.toNat_natCast,show ((n:Int)+1).toNat=n+1 by omega] at hs
      have hcast:((n+1:Nat):Int)=(n:Int)+1:=by omega
      rw[hcast]
      exact he.trans hs
  have hh:=hnat d.toNat (by omega)
  rw[Int.toNat_of_nonneg hd.1] at hh
  exact hh

theorem convolution_result (k:Int) (values coefficients written:List Int) (hk:1 ≤ k)
    (hn:Zlength coefficients=Zlength values) (hl:Zlength coefficients ≤ 1000000007)
    (hc:CoefficientPrefix k coefficients) (hw:Zlength written=Zlength values)
    (hp:ConvolutionPrefix values coefficients written):written=Result k.toNat values := by
  apply (ListLib.list_eq_ext _ _ 0).mpr
  refine ⟨by change Zlength written=Zlength _;rw[result_length,hw],?_⟩
  intro i hi
  change 0 ≤ i ∧ i < Zlength written at hi
  have hi':0 ≤ i ∧ i < Zlength values:=by omega
  change Znth i written 0=Znth i (Result k.toNat values) 0
  rw[hp i hi,result_read k.toNat values i hi']
  have hcast:((i.toNat+1:Nat):Int)=i+1:=by omega
  rw[←hcast,range_nat]
  unfold Conv
  apply (cast_mod_eq _ _).mp
  rw[Int.cast_sum,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hj':j ≤ i.toNat:=by have ht:=Finset.mem_range.mp hj;omega
  have hij:0 ≤ i-(j:Int) ∧ i-(j:Int) < Zlength coefficients:=by omega
  rw[Int.cast_mul,Int.cast_mul,coefficient_read k coefficients hk hl hc (i-j) hij,cast_mod,cast_mod]
  rw[show (i-(j:Int)).toNat=i.toNat-j by omega]

theorem convolution_final (k:Int) (values coefficients written:List Int) (hk:1 ≤ k)
    (hn:Zlength coefficients=Zlength values) (hl:Zlength coefficients ≤ 1000000007)
    (hc:CoefficientPrefix k coefficients) (hw:Zlength written=Zlength values)
    (hp:ConvolutionPrefix values coefficients written)
    (hb:∀i,0 ≤ i ∧ i < Zlength values → 0 ≤ Znth i values 0 ∧ Znth i values 0 < modulus):Spec k values written := by
  rw[convolution_result k values coefficients written hk hn hl hc hw hp]
  have hh:=result_iterates k.toNat values hb
  rw[Int.toNat_of_nonneg (by omega:0 ≤ k)] at hh
  exact hh

theorem identity_empty (values:List Int):IdentityPrefix values [] := by
  intro i hi
  change 0 ≤ i ∧ i < 0 at hi
  omega

theorem identity_step (values written:List Int) (i:Int) (hl:Zlength written=i) (hi:0 ≤ i)
    (hp:IdentityPrefix values written) :IdentityPrefix values (written++[Znth i values 0]) := by
  intro j hj
  rw[Zlength_app,Zlength_cons,Zlength_nil,hl] at hj
  by_cases hold:j < i
  · have he:Znth j (written++[Znth i values 0]) 0=Znth j written 0 :=ListLib.app_Znth1 0 written _ j (by change 0 ≤ j ∧ j < Zlength written;omega)
    rw[he]
    exact hp j (by omega)
  · have he:j=i:=by omega
    subst j
    rw[app_Znth2 0 written _ i (by omega),show i-Zlength written=0 by omega]
    rfl

theorem identity_final (values written:List Int) (hl:Zlength written=Zlength values)
    (hp:IdentityPrefix values written):Spec 0 values written := by
  have he:written=values := by
    apply (ListLib.list_eq_ext written values 0).mpr
    exact ⟨hl,hp⟩
  rw[he]
  refine ⟨[values],rfl,rfl,rfl,?_⟩
  intro i hi
  omega

theorem coefficient_initial (k:Int):CoefficientPrefix k [1] := by
  refine ⟨fun _=> rfl,?_⟩
  intro d hd
  change 1 ≤ d ∧ d < 1 at hd
  omega

theorem coefficient_append (k:Int) (coefficients:List Int) (d value:Int)
    (hl:Zlength coefficients=d) (hd:1 ≤ d) (hc:CoefficientPrefix k coefficients)
    (hv:value=(((Znth (d-1) coefficients 0%modulus)*((k-1+d)%modulus))%modulus*(Z.pow d 1000000005%modulus))%modulus):
    CoefficientPrefix k (coefficients++[value]) := by
  refine ⟨?_,?_⟩
  · intro h
    have he:Znth 0 (coefficients++[value]) 0=Znth 0 coefficients 0:=ListLib.app_Znth1 0 coefficients _ 0 (by change 0 ≤ (0:Int) ∧ 0 < Zlength coefficients;omega)
    rw[he]
    exact hc.1 (by omega)
  · intro j hj
    rw[Zlength_app,Zlength_cons,Zlength_nil,hl] at hj
    have hjold:Znth (j-1) (coefficients++[value]) 0=Znth (j-1) coefficients 0:=ListLib.app_Znth1 0 coefficients _ (j-1) (by change 0 ≤ j-1 ∧ j-1 < Zlength coefficients;omega)
    rw[hjold]
    by_cases h:j < d
    · have he:Znth j (coefficients++[value]) 0=Znth j coefficients 0:=ListLib.app_Znth1 0 coefficients _ j (by change 0 ≤ j ∧ j < Zlength coefficients;omega)
      rw[he]
      exact hc.2 j (by omega)
    · have he:j=d:=by omega
      subst j
      rw[app_Znth2 0 coefficients _ d (by omega),show d-Zlength coefficients=0 by omega]
      exact hv

theorem convolution_empty (values coefficients:List Int):ConvolutionPrefix values coefficients [] := by
  intro i hi
  change 0 ≤ i ∧ i < 0 at hi
  omega

theorem accumulator_initial (values coefficients:List Int) (i:Int):ConvolutionAccumulator values coefficients i 0 0 := by
  unfold ConvolutionAccumulator
  rw[range_zero]
  rfl

theorem accumulator_step (values coefficients:List Int) (i j s:Int) (hj:0 ≤ j)
    (hs:ConvolutionAccumulator values coefficients i j s):
    ConvolutionAccumulator values coefficients i (j+1) ((s+Znth (i-j) coefficients 0*(Znth j values 0%modulus))%modulus) := by
  unfold ConvolutionAccumulator at *
  rw[range_step _ j hj,hs]
  simp only[Int.add_emod,Int.emod_emod]

theorem convolution_append (values coefficients written:List Int) (i s:Int)
    (hl:Zlength written=i) (hi:0 ≤ i) (hp:ConvolutionPrefix values coefficients written)
    (hs:ConvolutionAccumulator values coefficients i (i+1) s):ConvolutionPrefix values coefficients (written++[s]) := by
  intro j hj
  rw[Zlength_app,Zlength_cons,Zlength_nil,hl] at hj
  by_cases h:j < i
  · have he:Znth j (written++[s]) 0=Znth j written 0:=ListLib.app_Znth1 0 written _ j (by change 0 ≤ j ∧ j < Zlength written;omega)
    rw[he]
    exact hp j (by omega)
  · have he:j=i:=by omega
    subst j
    rw[app_Znth2 0 written _ i (by omega),show i-Zlength written=0 by omega]
    exact hs

theorem rem_eq_mod (x:Int) (hx:0 ≤ x):Z.rem x 1000000007=x%modulus :=
  Int.tmod_eq_emod_of_nonneg hx

theorem rem_bounds (x:Int) (hx:0 ≤ x):0 ≤ Z.rem x 1000000007 ∧ Z.rem x 1000000007 < 1000000007 := by
  rw[rem_eq_mod x hx]
  exact mod_bounds x

theorem shift_one (x:Int):Z.shiftr x 1=x/2 := by
  change x >>> 1=x/2
  rw[Int.shiftRight_eq_div_pow]
  rfl

theorem land_one (x:Int):Z.land x 1=x%2 := by
  have hh:=Z.land_ones x 1 (by omega)
  change Z.land x 1=Int.fmod x 2 at hh
  rw[Int.fmod_eq_emod_of_nonneg x (by omega)] at hh
  exact hh

theorem shift_bounds (x:Int) (hx:0 ≤ x):0 ≤ Z.shiftr x 1 ∧ Z.shiftr x 1 ≤ x := by
  rw[shift_one]
  omega

theorem shift_odd (x:Int) (hx:Z.land x 1≠0):x=2*Z.shiftr x 1+1 := by
  rw[land_one] at hx
  rw[shift_one]
  omega

theorem shift_even (x:Int) (hx:Z.land x 1=0):x=2*Z.shiftr x 1 := by
  rw[land_one] at hx
  rw[shift_one]
  omega

theorem mod_product_bounds (x y:Int) (hx:0 ≤ x ∧ x < modulus) (hy:0 ≤ y ∧ y < modulus):
    0 ≤ x*y ∧ x*y ≤ 1000000012000000036 := by
  have hl:=mul_nonneg hx.1 hy.1
  have hu:=mul_le_mul (by change x ≤ 1000000006;change 0 ≤ x ∧ x < 1000000007 at hx;omega :x ≤ 1000000006)
    (by change y ≤ 1000000006;change 0 ≤ y ∧ y < 1000000007 at hy;omega:y ≤ 1000000006) hy.1 (by omega:0 ≤ (1000000006:Int))
  norm_num only at hu
  exact ⟨hl,hu⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P064_223C_partial_sums_lib
