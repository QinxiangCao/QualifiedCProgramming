import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib
open AUXLib
open scoped BigOperators

def BinaryValue (digits:List Int) : Int := digits.foldl (fun a b=>2*a+b) 0
def BinaryDigits (digits:List Int) : Prop := Forall (fun z=>z=0 ∨ z=1) digits
def BinaryRep (v:Int) (digits:List Int) : Prop := digits≠[] ∧ BinaryDigits digits ∧ BinaryValue digits=v ∧
  ((v=0 ∧ digits=[0]) ∨ (0<v ∧ Znth 0 digits 0=1))
def DigitCount (digits:List Int) (d:Int) : Int := List.count d digits

def GambitPair (a b k:Int) (q:List Int×List Int) : Prop :=
  Zlength q.1=a+b ∧ Zlength q.2=a+b ∧ BinaryDigits q.1 ∧ BinaryDigits q.2 ∧
  DigitCount q.1 0=a ∧ DigitCount q.1 1=b ∧ DigitCount q.2 0=a ∧ DigitCount q.2 1=b ∧
  Znth 0 q.1 0=1 ∧ Znth 0 q.2 0=1 ∧ BinaryValue q.2≤BinaryValue q.1 ∧
  ∃diff,BinaryRep (BinaryValue q.1-BinaryValue q.2) diff ∧ DigitCount diff 1=k

def Pre (_a _b _k:Int) : Prop := True
def Spec (a b k:Int) (out:Option (List Int×List Int)) : Prop :=
  (out=none ∧ ¬∃q,GambitPair a b k q) ∨ ∃q,out=some q ∧ GambitPair a b k q

def GambitX (a b:Int) : List Int := List.replicate b.toNat 1++List.replicate a.toNat 0
def GambitSource (a b k:Int) : Int := if k≤a then b-1 else a+b-1-k
def GambitTarget (a b k:Int) : Int := if k≤a then b-1+k else a+b-1
def GambitY (a b k:Int) : List Int := if k=0 then GambitX a b else
  replace_Znth (GambitTarget a b k) 1 (replace_Znth (GambitSource a b k) 0 (GambitX a b))
def EncodeDigits (digits:List Int) : List Int := digits.map (fun d=>d+48)
def CanonicalGambit (a b k:Int) : Prop := GambitPair a b k (GambitX a b,GambitY a b k)
def GambitImpossible (a b k:Int) : Prop := ¬∃q,GambitPair a b k q

theorem digit_count_sum (digits:List Int) (d:Int) : DigitCount digits d=
    SumLib.sum (fun i:Int=>0≤i ∧ i<Zlength digits) (fun i=>if Znth i digits 0=d then 1 else 0) := by
  induction digits with
  | nil =>
    rw[Zlength_nil,SumLib.sum_Z_range_empty 0 0 _ (by omega)]
    rfl
  | cons x xs ih =>
    rw[SumLib.sum_Z_range_Znth_cons 0 x xs (fun v=>if v=d then 1 else 0),←ih]
    unfold DigitCount
    by_cases he:x=d
    · subst x
      rw[List.count_cons_self,if_pos rfl,Int.natCast_add]
      omega
    · rw[List.count_cons_of_ne he,if_neg he,Int.zero_add]

theorem digit_count_card (digits:List Int) (d:Int) : DigitCount digits d=
    ((Finset.filter (fun i=>Znth i digits 0=d) (Finset.Ico 0 (Zlength digits))).card:Int) := by
  rw[digit_count_sum,SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib.range_finset_sum]
  rw[←Finset.sum_boole]

theorem value_acc (digits:List Int) (acc:Int) : digits.foldl (fun a b=>2*a+b) acc=(2:Int)^digits.length*acc+BinaryValue digits := by
  induction digits generalizing acc with
  | nil => change acc=1*acc+0;ring
  | cons x xs ih =>
    change xs.foldl (fun a b=>2*a+b) (2*acc+x)=(2:Int)^(xs.length+1)*acc+xs.foldl (fun a b=>2*a+b) (2*0+x)
    rw[ih,ih,pow_succ]
    ring

theorem value_cons (x:Int) (xs:List Int) : BinaryValue (x::xs)=(2:Int)^xs.length*x+BinaryValue xs := by
  change xs.foldl (fun a b=>2*a+b) (2*0+x)=_
  rw[value_acc]
  ring

theorem value_append (xs ys:List Int) : BinaryValue (xs++ys)=(2:Int)^ys.length*BinaryValue xs+BinaryValue ys := by
  unfold BinaryValue
  rw[List.foldl_append]
  exact value_acc ys _

theorem value_zeros (n:Nat) : BinaryValue (List.replicate n 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw[List.replicate_succ,value_cons,ih,Int.mul_zero,Int.zero_add]

theorem value_ones (n:Nat) : BinaryValue (List.replicate n 1)=(2:Int)^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw[List.replicate_succ,value_cons,ih,List.length_replicate,pow_succ];ring

theorem value_bounds (xs:List Int) (hd:BinaryDigits xs) : 0≤BinaryValue xs ∧ BinaryValue xs≤(2:Int)^xs.length-1 := by
  induction hd with
  | nil => change 0≤(0:Int) ∧ (0:Int)≤1-1;omega
  | @cons x xs hx ht ih =>
    rw[value_cons,List.length_cons,pow_succ]
    have hp:0<(2:Int)^xs.length := pow_pos (by omega) _
    rcases hx with rfl|rfl <;> constructor <;> nlinarith

theorem value_ones_lower (xs:List Int) (hd:BinaryDigits xs) : (2:Int)^(List.count 1 xs)-1≤BinaryValue xs := by
  induction hd with
  | nil => change (1:Int)-1≤0;omega
  | @cons x xs hx ht ih =>
    rw[value_cons]
    rcases hx with rfl|rfl
    · rw[List.count_cons_of_ne (by omega : (0:Int)≠1),Int.mul_zero,Int.zero_add];exact ih
    · rw[List.count_cons_self,pow_succ,Int.mul_one]
      have hp:(2:Int)^(List.count 1 xs)≤(2:Int)^xs.length := pow_le_pow_right₀ (by omega) List.count_le_length
      omega

theorem digits_replicate (n:Nat) (d:Int) (hd:d=0 ∨ d=1) : BinaryDigits (List.replicate n d) :=
  Forall.iff_forall_mem.mpr (fun x hx=>by have he:=List.mem_replicate.mp hx;rw[he.2];exact hd)

theorem digits_append (xs ys:List Int) (hx:BinaryDigits xs) (hy:BinaryDigits ys) : BinaryDigits (xs++ys) := by
  apply Forall.iff_forall_mem.mpr
  intro x h
  rcases List.mem_append.mp h with h|h
  · exact hx.mem h
  · exact hy.mem h

theorem x_length (a b:Int) (ha:0≤a) (hb:0≤b) : Zlength (GambitX a b)=a+b := by
  change ((List.replicate b.toNat (1:Int)++List.replicate a.toNat (0:Int)).length:Int)=a+b
  rw[List.length_append,List.length_replicate,List.length_replicate,Int.natCast_add,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb]
  omega

theorem x_digits (a b:Int) : BinaryDigits (GambitX a b) :=
  digits_append _ _ (digits_replicate b.toNat 1 (Or.inr rfl)) (digits_replicate a.toNat 0 (Or.inl rfl))

theorem x_counts (a b:Int) (ha:0≤a) (hb:0≤b) : DigitCount (GambitX a b) 0=a ∧ DigitCount (GambitX a b) 1=b := by
  unfold DigitCount GambitX
  simp only[List.count_append,List.count_replicate,show ((1:Int)==0)=false by rfl,show ((0:Int)==1)=false by rfl,BEq.rfl,Bool.false_eq_true,if_false,if_true,Nat.zero_add,Nat.add_zero,Int.toNat_of_nonneg ha,Int.toNat_of_nonneg hb]
  exact ⟨True.intro,True.intro⟩

theorem count_cons (x:Int) (xs:List Int) (d:Int) : DigitCount (x::xs) d=DigitCount xs d+(if x=d then 1 else 0) := by
  unfold DigitCount
  by_cases he:x=d
  · subst x
    rw[List.count_cons_self,if_pos rfl,Int.natCast_add]
    rfl
  · rw[List.count_cons_of_ne he,if_neg he,Int.add_zero]

theorem digits_replace (xs:List Int) (i v:Int) (hd:BinaryDigits xs) (hv:v=0 ∨ v=1) : BinaryDigits (replace_Znth i v xs) := by
  unfold replace_Znth
  generalize i.toNat=k
  induction hd generalizing k with
  | nil => cases k <;> exact Forall.nil
  | @cons x xs hx ht ih =>
    cases k with
    | zero => exact Forall.cons hv ht
    | succ k => exact Forall.cons hx (ih k)

theorem count_replace (xs:List Int) (i v d:Int) (hi:0≤i ∧ i<Zlength xs) :
    DigitCount (replace_Znth i v xs) d=DigitCount xs d+(if v=d then 1 else 0)-(if Znth i xs 0=d then 1 else 0) := by
  induction xs generalizing i with
  | nil => change 0≤i ∧ i<0 at hi;omega
  | cons x xs ih =>
    rw[Zlength_cons] at hi
    by_cases hz:i=0
    · subst i
      change DigitCount (v::xs) d=DigitCount (x::xs) d+(if v=d then 1 else 0)-(if x=d then 1 else 0)
      rw[count_cons,count_cons]
      omega
    · rw[replace_Znth_cons i v x xs (by omega),Znth_cons 0 i x xs (by omega),count_cons,count_cons,ih (i-1) (by omega)]
      omega

theorem value_replace (xs:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength xs) :
    BinaryValue (replace_Znth i v xs)=BinaryValue xs+(v-Znth i xs 0)*(2:Int)^(Zlength xs-1-i).toNat := by
  induction xs generalizing i with
  | nil => change 0≤i ∧ i<0 at hi;omega
  | cons x xs ih =>
    have hlen:=Zlength_nonneg xs
    rw[Zlength_cons] at hi ⊢
    by_cases hz:i=0
    · subst i
      change BinaryValue (v::xs)=BinaryValue (x::xs)+(v-x)*(2:Int)^(Zlength xs+1-1-0).toNat
      rw[value_cons,value_cons,show (Zlength xs+1-1-0).toNat=xs.length by change (((xs.length:Int)+1-1-0).toNat)=xs.length;omega]
      ring
    · rw[replace_Znth_cons i v x xs (by omega),value_cons,value_cons,Znth_cons 0 i x xs (by omega),ih (i-1) (by omega)]
      have hl:(replace_Znth (i-1) v xs).length=xs.length := by have hh:=Zlength_replace_Znth xs (i-1) v;exact Int.ofNat_inj.mp hh
      rw[hl,show Zlength xs-1-(i-1)=Zlength xs+1-1-i by omega]
      ring

theorem x_read_one (a b i:Int) (hb:0≤b) (hi:0≤i ∧ i<b) : Znth i (GambitX a b) 0=1 := by
  have hl:Zlength (List.replicate b.toNat (1:Int))=b := by change ((List.replicate b.toNat (1:Int)).length:Int)=b;rw[List.length_replicate];omega
  unfold GambitX
  have he:Znth i (List.replicate b.toNat (1:Int)++List.replicate a.toNat (0:Int)) 0=Znth i (List.replicate b.toNat (1:Int)) 0 := ListLib.app_Znth1 0 _ _ i (by change 0≤i ∧ i<Zlength (List.replicate b.toNat (1:Int));omega)
  rw[he]
  exact Znth_repeat_lt 0 b.toNat i 1 (by change 0≤i ∧ i<(b.toNat:Int);omega)

theorem x_read_zero (a b i:Int) (ha:0≤a) (hb:0≤b) (hi:b≤i ∧ i<a+b) : Znth i (GambitX a b) 0=0 := by
  have hl:Zlength (List.replicate b.toNat (1:Int))=b := by change ((List.replicate b.toNat (1:Int)).length:Int)=b;rw[List.length_replicate];omega
  unfold GambitX
  rw[app_Znth2 0 _ _ i (by omega),hl]
  exact Znth_repeat_lt 0 a.toNat (i-b) 0 (by change 0≤i-b ∧ i-b<(a.toNat:Int);omega)

theorem rep_zero : BinaryRep 0 [0] :=
  ⟨List.cons_ne_nil _ _,Forall.cons (Or.inl rfl) Forall.nil,rfl,Or.inl ⟨rfl,rfl⟩⟩

theorem pair_zero (a b:Int) (ha:0≤a) (hb:1≤b) : CanonicalGambit a b 0 := by
  have hl:=x_length a b ha (by omega)
  have hd:=x_digits a b
  have hc:=x_counts a b ha (by omega)
  have hf:=x_read_one a b 0 (by omega) (by omega)
  unfold CanonicalGambit GambitY
  rw[if_pos rfl]
  refine ⟨hl,hl,hd,hd,hc.1,hc.2,hc.1,hc.2,hf,hf,le_refl _,[0],?_,?_⟩
  · rw[Int.sub_self];exact rep_zero
  · rfl

theorem ones_zeros_rep (k t:Nat) (hk:0<k) :
    BinaryRep (((2:Int)^k-1)*(2:Int)^t) (List.replicate k 1++List.replicate t 0) ∧
    DigitCount (List.replicate k 1++List.replicate t 0) 1=k := by
  have hd:=digits_append _ _ (digits_replicate k 1 (Or.inr rfl)) (digits_replicate t 0 (Or.inl rfl))
  have hp:0<(2:Int)^k-1 := by have hh:1<(2:Int)^k := one_lt_pow₀ (by omega) (by omega);omega
  have ht:0<(2:Int)^t := pow_pos (by omega) _
  have hhead:Znth 0 (List.replicate k (1:Int)++List.replicate t 0) 0=1 := by
    obtain ⟨j,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
    rw[List.replicate_succ,List.cons_append,Znth0_cons]
  refine ⟨⟨?_,hd,?_,Or.inr ⟨mul_pos hp ht,hhead⟩⟩,?_⟩
  · intro he
    have hh:=congrArg List.length he
    rw[List.length_append,List.length_replicate,List.length_replicate,List.length_nil] at hh
    omega
  · rw[value_append,value_ones,value_zeros,List.length_replicate,Int.add_zero]
    ring
  · unfold DigitCount
    rw[List.count_append,List.count_replicate_self,List.count_replicate]
    change ((k+0:Nat):Int)=(k:Int)
    omega

theorem pair_swap (a b i j:Int) (ha:0≤a) (hb:2≤b) (hi:1≤i ∧ i<b) (hj:b≤j ∧ j<a+b) :
    GambitPair a b (j-i) (GambitX a b,replace_Znth j 1 (replace_Znth i 0 (GambitX a b))) := by
  let xs:=GambitX a b
  let mid:=replace_Znth i 0 xs
  let ys:=replace_Znth j 1 mid
  have hlx:Zlength xs=a+b := x_length a b ha (by omega)
  have hlm:Zlength mid=a+b := by unfold mid;rw[Zlength_replace_Znth,hlx]
  have hly:Zlength ys=a+b := by unfold ys;rw[Zlength_replace_Znth,hlm]
  have hxi:Znth i xs 0=1 := x_read_one a b i (by omega) (by omega)
  have hxj:Znth j xs 0=0 := x_read_zero a b j ha (by omega) hj
  have hmidj:Znth j mid 0=0 := by
    unfold mid
    rw[Znth_replace_Znth_Diff 0 xs i j 0 (by omega) (by omega) (by omega),hxj]
  have hdx:BinaryDigits xs := x_digits a b
  have hdy:BinaryDigits ys := digits_replace mid j 1 (digits_replace xs i 0 hdx (Or.inl rfl)) (Or.inr rfl)
  have hcx:=x_counts a b ha (by omega)
  have hcy:DigitCount ys 0=a ∧ DigitCount ys 1=b := by
    have hc0:=count_replace xs i 0 0 (by omega)
    have hc1:=count_replace xs i 0 1 (by omega)
    have hd0:=count_replace mid j 1 0 (by omega)
    have hd1:=count_replace mid j 1 1 (by omega)
    rw[hxi] at hc0 hc1
    rw[hmidj] at hd0 hd1
    norm_num only at hc0 hc1 hd0 hd1
    change DigitCount mid 0=_ at hc0
    change DigitCount mid 1=_ at hc1
    change DigitCount ys 0=_ at hd0
    change DigitCount ys 1=_ at hd1
    change DigitCount xs 0=a ∧ DigitCount xs 1=b at hcx
    omega
  have hhead:Znth 0 xs 0=1 := x_read_one a b 0 (by omega) (by omega)
  have hyhead:Znth 0 ys 0=1 := by
    unfold ys mid
    rw[Znth_replace_Znth_Diff 0 _ j 0 1 (by rw[Zlength_replace_Znth,hlx];omega) (by rw[Zlength_replace_Znth,hlx];omega) (by omega),Znth_replace_Znth_Diff 0 xs i 0 0 (by omega) (by omega) (by omega),hhead]
  have hv1:=value_replace xs i 0 (by omega)
  have hv2:=value_replace mid j 1 (by omega)
  rw[hxi,hlx] at hv1
  rw[hmidj,hlm] at hv2
  change BinaryValue mid=_ at hv1
  change BinaryValue ys=_ at hv2
  have hexp:(a+b-1-i).toNat=(j-i).toNat+(a+b-1-j).toNat := by omega
  have hval:BinaryValue xs-BinaryValue ys=((2:Int)^(j-i).toNat-1)*(2:Int)^(a+b-1-j).toNat := by
    rw[hexp,pow_add] at hv1
    nlinarith[hv1,hv2]
  obtain ⟨hrep,hcount⟩:=ones_zeros_rep (j-i).toNat (a+b-1-j).toNat (by omega)
  have hnon:0≤BinaryValue xs-BinaryValue ys := by
    rw[hval]
    have hpow:1≤(2:Int)^(j-i).toNat := one_le_pow₀ (by omega)
    have hpowt:0≤(2:Int)^(a+b-1-j).toNat := le_of_lt (pow_pos (by omega) _)
    exact mul_nonneg (by omega) hpowt
  change GambitPair a b (j-i) (xs,ys)
  unfold GambitPair
  dsimp only
  refine ⟨hlx,hly,hdx,hdy,hcx.1,hcx.2,hcy.1,hcy.2,hhead,hyhead,by omega,List.replicate (j-i).toNat 1++List.replicate (a+b-1-j).toNat 0,?_,?_⟩
  · change BinaryRep (BinaryValue xs-BinaryValue ys) _
    rw[hval]
    exact hrep
  · rw[hcount,Int.toNat_of_nonneg (by omega : 0≤j-i)]

theorem pair_positive (a b k:Int) (ha:1≤a) (hb:2≤b) (hk:1≤k ∧ k≤a+b-2) : CanonicalGambit a b k := by
  unfold CanonicalGambit GambitY
  rw[if_neg (by omega : k≠0)]
  unfold GambitSource GambitTarget
  by_cases hka:k≤a
  · rw[if_pos hka,if_pos hka]
    have hh:=pair_swap a b (b-1) (b-1+k) (by omega) hb (by omega) (by omega)
    rw[show b-1+k-(b-1)=k by omega] at hh
    exact hh
  · rw[if_neg hka,if_neg hka]
    have hh:=pair_swap a b (a+b-1-k) (a+b-1) (by omega) hb (by omega) (by omega)
    rw[show a+b-1-(a+b-1-k)=k by omega] at hh
    exact hh

theorem digits_no_one (xs:List Int) (hd:BinaryDigits xs) (hc:DigitCount xs 1=0) : Forall (fun x=>x=0) xs := by
  have hn:1∉xs := List.count_eq_zero.mp (by unfold DigitCount at hc;omega)
  apply Forall.iff_forall_mem.mpr
  intro x hx
  rcases hd.mem hx with h|h
  · exact h
  · subst x;exact False.elim (hn hx)

theorem digits_no_zero (xs:List Int) (hd:BinaryDigits xs) (hc:DigitCount xs 0=0) : Forall (fun x=>x=1) xs := by
  have hn:0∉xs := List.count_eq_zero.mp (by unfold DigitCount at hc;omega)
  apply Forall.iff_forall_mem.mpr
  intro x hx
  rcases hd.mem hx with h|h
  · subst x;exact False.elim (hn hx)
  · exact h

theorem all_zero_value (xs:List Int) (hd:Forall (fun x=>x=0) xs) : BinaryValue xs=0 := by
  induction hd with
  | nil => rfl
  | @cons x xs hx ht ih => rw[value_cons,hx,ih,Int.mul_zero,Int.zero_add]

theorem all_one_value (xs:List Int) (hd:Forall (fun x=>x=1) xs) : BinaryValue xs=(2:Int)^xs.length-1 := by
  induction hd with
  | nil => rfl
  | @cons x xs hx ht ih => rw[value_cons,hx,ih,List.length_cons,pow_succ];ring

theorem single_one_value (xs:List Int) (hd:BinaryDigits xs) (hc:DigitCount xs 1=1) (hhead:Znth 0 xs 0=1) :
    BinaryValue xs=(2:Int)^(xs.length-1) := by
  cases xs with
  | nil => change (0:Int)=1 at hhead;omega
  | cons x xs =>
    change x=1 at hhead
    subst x
    have ht:BinaryDigits xs := Forall.iff_forall_mem.mpr (fun x hx=>hd.mem (List.mem_cons.mpr (Or.inr hx)))
    rw[count_cons,if_pos rfl] at hc
    have hz:=all_zero_value xs (digits_no_one xs ht (by omega))
    rw[value_cons,hz,Int.mul_one,Int.add_zero,List.length_cons,Nat.add_sub_cancel]

theorem rep_zero_count (xs:List Int) (hr:BinaryRep 0 xs) : DigitCount xs 1=0 := by
  rcases hr.2.2.2 with ⟨_,he⟩|⟨hpos,_⟩
  · rw[he];rfl
  · omega

theorem pair_equal_zero (a b k:Int) (xs ys:List Int) (hp:GambitPair a b k (xs,ys)) (he:BinaryValue xs=BinaryValue ys) : k=0 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,diff,hr,hc⟩:=hp
  rw[he,Int.sub_self] at hr
  have hh:=rep_zero_count diff hr
  omega

theorem impossible_single_one (a k:Int) (hk:0<k) : GambitImpossible a 1 k := by
  intro ⟨⟨xs,ys⟩,hp⟩
  dsimp only[GambitPair] at hp
  obtain ⟨hlx,hly,hdx,hdy,hcx0,hcx1,hcy0,hcy1,hheadx,hheady,hge,hrest⟩:=hp
  have hl:xs.length=ys.length := by change (xs.length:Int)=a+1 at hlx;change (ys.length:Int)=a+1 at hly;omega
  have he:BinaryValue xs=BinaryValue ys := by rw[single_one_value xs hdx hcx1 hheadx,single_one_value ys hdy hcy1 hheady,hl]
  have hh:=pair_equal_zero a 1 k xs ys ⟨hlx,hly,hdx,hdy,hcx0,hcx1,hcy0,hcy1,hheadx,hheady,hge,hrest⟩ he
  omega

theorem impossible_all_ones (b k:Int) (hk:0<k) : GambitImpossible 0 b k := by
  intro ⟨⟨xs,ys⟩,hp⟩
  dsimp only[GambitPair] at hp
  obtain ⟨hlx,hly,hdx,hdy,hcx0,hcx1,hcy0,hcy1,hheadx,hheady,hge,hrest⟩:=hp
  have hl:xs.length=ys.length := by change (xs.length:Int)=0+b at hlx;change (ys.length:Int)=0+b at hly;omega
  have he:BinaryValue xs=BinaryValue ys := by rw[all_one_value xs (digits_no_zero xs hdx hcx0),all_one_value ys (digits_no_zero ys hdy hcy0),hl]
  have hh:=pair_equal_zero 0 b k xs ys ⟨hlx,hly,hdx,hdy,hcx0,hcx1,hcy0,hcy1,hheadx,hheady,hge,hrest⟩ he
  omega

theorem impossible_span (a b k:Int) (hb:2≤b) (hk:a+b-2<k) : GambitImpossible a b k := by
  intro ⟨⟨xs,ys⟩,hp⟩
  dsimp only[GambitPair] at hp
  obtain ⟨hlx,hly,hdx,hdy,hcx0,hcx1,hcy0,hcy1,hheadx,hheady,hge,diff,hr,hcdiff⟩:=hp
  have hxbound:=value_bounds xs hdx
  cases ys with
  | nil => change (0:Int)=1 at hheady;omega
  | cons y ys =>
    change y=1 at hheady
    subst y
    have ht:BinaryDigits ys := Forall.iff_forall_mem.mpr (fun x hx=>hdy.mem (List.mem_cons.mpr (Or.inr hx)))
    rw[count_cons,if_pos rfl] at hcy1
    have hn:1≤List.count 1 ys := by unfold DigitCount at hcy1;omega
    have hpow:2≤(2:Int)^(List.count 1 ys) := by
      have hh:=pow_le_pow_right₀ (a:=(2:Int)) (by omega) hn
      simpa only[pow_one] using hh
    have hylow:=value_ones_lower ys ht
    have hlen:xs.length=ys.length+1 := by
      change (xs.length:Int)=a+b at hlx
      change ((ys.length+1:Nat):Int)=a+b at hly
      omega
    rw[hlen,pow_succ] at hxbound
    have hdlo:=value_ones_lower diff hr.2.1
    have hcount:ys.length≤List.count 1 diff := by
      change ((ys.length+1:Nat):Int)=a+b at hly
      unfold DigitCount at hcdiff
      omega
    have hpowdiff:(2:Int)^ys.length≤(2:Int)^(List.count 1 diff) := pow_le_pow_right₀ (by omega) hcount
    have hv:=hr.2.2.1
    rw[value_cons,Int.mul_one] at hv
    omega

theorem encode_length (xs:List Int) : Zlength (EncodeDigits xs)=Zlength xs := by
  change ((xs.map (fun d=>d+48)).length:Int)=(xs.length:Int)
  rw[List.length_map]

theorem encode_read (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs) : Znth i (EncodeDigits xs) 0=Znth i xs 0+48 := by
  exact ListLib.Znth_map (fun d=>d+48) xs i 0 0 hi

theorem encode_replace (xs:List Int) (i v:Int) : EncodeDigits (replace_Znth i v xs)=replace_Znth i (v+48) (EncodeDigits xs) :=
  ListLib.map_replace_Znth (fun d=>d+48) i xs v

theorem encode_x (a b:Int) : EncodeDigits (GambitX a b)=List.replicate b.toNat 49++List.replicate a.toNat 48 := by
  unfold EncodeDigits GambitX
  rw[List.map_append,List.map_replicate,List.map_replicate]
  rfl

theorem y_length (a b k:Int) (ha:0≤a) (hb:0≤b) : Zlength (GambitY a b k)=a+b := by
  unfold GambitY
  split_ifs
  · exact x_length a b ha hb
  · rw[Zlength_replace_Znth,Zlength_replace_Znth,x_length a b ha hb]

theorem replace_append (xs ys:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength xs) :
    replace_Znth i v (xs++ys)=replace_Znth i v xs++ys := by
  exact ListLib.replace_Znth_app_l i v xs ys hi.1 hi.2

theorem encode_y_bytes (a b k i j:Int) (ha:1≤a) (hb:2≤b) (hk:1≤k ∧ k≤a+b-2)
    (hi:i=GambitSource a b k) (hj:j=GambitTarget a b k) :
    EncodeDigits (GambitY a b k)++[0]=replace_Znth j 49 (replace_Znth i 48 (EncodeDigits (GambitX a b)++[0])) := by
  have hbi:0≤i ∧ i<a+b := by
    rw[hi];unfold GambitSource;split_ifs <;> omega
  have hbj:0≤j ∧ j<a+b := by
    rw[hj];unfold GambitTarget;split_ifs <;> omega
  have hl:=encode_length (GambitX a b)
  rw[x_length a b (by omega) (by omega)] at hl
  have hlr:=Zlength_replace_Znth (EncodeDigits (GambitX a b)) i 48
  rw[replace_append (EncodeDigits (GambitX a b)) [0] i 48 (by omega),replace_append _ [0] j 49 (by omega)]
  unfold GambitY
  rw[if_neg (by omega : k≠0),encode_replace,encode_replace,←hi,←hj]
  rfl

theorem repeat_snoc (d n:Int) (hn:0≤n) : List.replicate (n+1).toNat d=List.replicate n.toNat d++[d] := by
  rw[show (n+1).toNat=n.toNat+1 by omega,List.replicate_succ']

theorem spec_some (a b k:Int) (h:CanonicalGambit a b k) : Spec a b k (some (GambitX a b,GambitY a b k)) :=
  Or.inr ⟨_,rfl,h⟩

theorem spec_none (a b k:Int) (h:GambitImpossible a b k) : Spec a b k none := Or.inl ⟨rfl,h⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P062_1492D_geniuss_gambit_lib
