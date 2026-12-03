import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib
open AUXLib
open scoped BigOperators
namespace Fishing
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib (range_finset_sum)
end Fishing
namespace Geo
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P055_567C_geometric_progression_lib (nth_mem mem_index)
end Geo
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (append_read append_last)
end Wood

def TripleStep (a b:List Int) : Prop := ∃i j,(0≤i ∧ i<Zlength a) ∧ (0≤j ∧ j<Zlength a) ∧ i≠j ∧
  b=replace_Znth j (Znth j a 0/3) (replace_Znth i (3*Znth i a 0) a)

def TripleTrace (xs:List Int) (moves:Int) : Prop := ∃states:List (List Int),
  Zlength states=moves+1 ∧ Znth 0 states []=xs ∧
  (∀q,0≤q ∧ q<moves→TripleStep (Znth q states []) (Znth (q+1) states [])) ∧
  Forall (fun x=>x=0) (Znth moves states [])
def TripleReach (l r moves:Int) : Prop := TripleTrace (SumLib.Zrange l (r+1)) moves
def Pre (_l _r:Int) : Prop := True
def Spec (l r out:Int) : Prop := (0≤out ∧ TripleReach l r out) ∧ ∀q,(0≤q ∧ TripleReach l r q)→ out≤q

def TripleTablesBridge (fvs pres:List Int) : Prop :=
  Zlength fvs=200005 ∧ Zlength pres=200005 ∧ Znth 0 fvs 0=0 ∧ Znth 0 pres 0=0 ∧
  (∀i,1≤i ∧ i<200005→ Znth i fvs 0=Znth (i/3) fvs 0+1) ∧
  (∀i,1≤i ∧ i<200005→ Znth i pres 0=Znth (i-1) pres 0+Znth i fvs 0)
def TripleTablesPrefix (fvs pres:List Int) (n:Int) : Prop :=
  Zlength fvs=n ∧ Zlength pres=n ∧ (1≤n ∧ n≤200005) ∧ Znth 0 fvs 0=0 ∧ Znth 0 pres 0=0 ∧
  (∀i,0≤i ∧ i<n→ 0≤Znth i fvs 0 ∧ Znth i fvs 0≤i) ∧
  (∀i,0≤i ∧ i<n→ 0≤Znth i pres 0 ∧ Znth i pres 0≤200005*i) ∧
  (∀i,1≤i ∧ i<n→ Znth i fvs 0=Znth (i/3) fvs 0+1) ∧
  (∀i,1≤i ∧ i<n→ Znth i pres 0=Znth (i-1) pres 0+Znth i fvs 0)
def TripleOutputsPrefix (ls rs outs:List Int) (n:Int) : Prop :=
  Zlength outs=n ∧ ∀i,0≤i ∧ i<n→Spec (Znth i ls 0) (Znth i rs 0) (Znth i outs 0)
def TripleClosedFormBridge (fvs pres:List Int) : Prop := ∀l r,(1≤l ∧ l<r ∧ r≤200000)→
  Spec l r (2*Znth l fvs 0+(Znth r pres 0-Znth l pres 0))

def DigitNat (n:Nat) : Nat := if n=0 then 0 else DigitNat (n/3)+1
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)
def TripleDigits (x:Int) : Int := DigitNat x.toNat
def TriplePotential (xs:List Int) : Int := (xs.map TripleDigits).foldr (·+·) 0
def TripleMinDigits : List Int→Int
  | [] => 0
  | [x] => TripleDigits x
  | x::y::ys => min (TripleDigits x) (TripleMinDigits (y::ys))
def TripleRank (xs:List Int) : Int := TriplePotential xs+TripleMinDigits xs

theorem digit_nat_zero : DigitNat 0=0 := by rw[DigitNat,if_pos rfl]
theorem digit_nat_step (n:Nat) (hn:0<n) : DigitNat n=DigitNat (n/3)+1 := by rw[DigitNat,if_neg (by omega)]
theorem digits_zero : TripleDigits 0=0 := by change (DigitNat 0:Int)=0;rw[digit_nat_zero];rfl
theorem digits_nonneg (x:Int) : 0≤TripleDigits x := Int.natCast_nonneg _
theorem digits_step (x:Int) (hx:0<x) : TripleDigits x=TripleDigits (x/3)+1 := by
  lift x to Nat using (by omega : 0≤x)
  change (DigitNat x:Int)=(DigitNat (x/3):Int)+1
  rw[digit_nat_step x (by omega),Int.natCast_add]
  rfl

theorem digits_positive (x:Int) (hx:0<x) : 0<TripleDigits x := by
  rw[digits_step x hx]
  have :=digits_nonneg (x/3)
  omega

theorem digits_mul (x:Int) (hx:0<x) : TripleDigits (3*x)=TripleDigits x+1 := by
  rw[digits_step (3*x) (by omega),show 3*x/3=x by omega]

theorem digits_div (x:Int) (hx:0<x) : TripleDigits (x/3)=TripleDigits x-1 := by
  have :=digits_step x hx
  omega

theorem digit_nat_monotone (a b:Nat) (hab:a≤b) : DigitNat a≤DigitNat b := by
  induction b using Nat.strong_induction_on generalizing a with
  | h b ih =>
    by_cases ha:a=0
    · rw[ha,digit_nat_zero]
      omega
    have hb:0<b := by omega
    have hdiv:a/3≤b/3 := Nat.div_le_div_right hab
    have hh:=ih (b/3) (Nat.div_lt_self hb (by omega)) (a/3) hdiv
    rw[digit_nat_step a (by omega),digit_nat_step b hb]
    omega

theorem digits_monotone (x y:Int) (hxy:x≤y) : TripleDigits x≤TripleDigits y := by
  exact Int.ofNat_le.mpr (digit_nat_monotone x.toNat y.toNat (Int.toNat_le_toNat hxy))

theorem digits_eq_zero (x:Int) (hx:0≤x) : TripleDigits x=0 ↔ x=0 := by
  constructor
  · intro h
    by_contra hne
    have :=digits_positive x (by omega)
    omega
  · intro h;rw[h,digits_zero]

theorem potential_nonneg (xs:List Int) : 0≤TriplePotential xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    change 0≤TripleDigits x+TriplePotential xs
    have :=digits_nonneg x
    omega

theorem min_nonneg (xs:List Int) : 0≤TripleMinDigits xs := by
  induction xs with
  | nil => exact le_refl 0
  | cons x xs ih =>
    cases xs with
    | nil => exact digits_nonneg x
    | cons y ys => exact le_min (digits_nonneg x) ih

theorem rank_nonneg (xs:List Int) : 0≤TripleRank xs := add_nonneg (potential_nonneg xs) (min_nonneg xs)

theorem min_le_member (xs:List Int) (x:Int) (hx:x∈xs) : TripleMinDigits xs≤TripleDigits x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl|hx
    · cases ys with
      | nil => exact le_refl _
      | cons z zs => exact min_le_left _ _
    · cases ys with
      | nil => cases hx
      | cons z zs => exact (min_le_right _ _).trans (ih hx)

theorem lower_min (xs:List Int) (c:Int) (hne:xs≠[]) (hb:∀x,x∈xs→ c≤TripleDigits x) : c≤TripleMinDigits xs := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    have hx:=hb x (List.mem_cons.mpr (Or.inl rfl))
    cases xs with
    | nil => exact hx
    | cons y ys =>
      exact le_min hx (ih (List.cons_ne_nil _ _) (fun z hz=>hb z (List.mem_cons.mpr (Or.inr hz))))

theorem min_attained (xs:List Int) (hne:xs≠[]) : ∃x,x∈xs ∧ TripleMinDigits xs=TripleDigits x := by
  induction xs with
  | nil => exact False.elim (hne rfl)
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨x,List.mem_cons.mpr (Or.inl rfl),rfl⟩
    | cons y ys =>
      obtain ⟨z,hz,he⟩:=ih (List.cons_ne_nil _ _)
      by_cases hx:TripleDigits x≤TripleMinDigits (y::ys)
      · exact ⟨x,List.mem_cons.mpr (Or.inl rfl),min_eq_left hx⟩
      · exact ⟨z,List.mem_cons.mpr (Or.inr hz),(min_eq_right (by omega)).trans he⟩

theorem rank_original (xs:List Int) (hn:Forall (fun x=>0≤x) xs) :
    TripleRank xs=TriplePotential xs+(if 0∈xs then 0 else TripleMinDigits xs) := by
  unfold TripleRank
  by_cases hzero:0∈xs
  · rw[if_pos hzero]
    have hh:=min_le_member xs 0 hzero
    rw[digits_zero] at hh
    have :=min_nonneg xs
    omega
  · rw[if_neg hzero]

theorem potential_as_sum (xs:List Int) : TriplePotential xs=∑i∈Finset.Ico 0 (Zlength xs),TripleDigits (Znth i xs 0) := by
  have he:=SumLib.list_sum_map_as_Z_range_sum 0 TripleDigits xs
  change TriplePotential xs=_ at he
  rw[he,Fishing.range_finset_sum]

theorem potential_replace (xs:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength xs) :
    TriplePotential (replace_Znth i v xs)=TriplePotential xs+TripleDigits v-TripleDigits (Znth i xs 0) := by
  rw[potential_as_sum,potential_as_sum,Zlength_replace_Znth]
  have he:(∑j∈Finset.Ico 0 (Zlength xs),TripleDigits (Znth j (replace_Znth i v xs) 0))=
      ∑j∈Finset.Ico 0 (Zlength xs),(TripleDigits (Znth j xs 0)+(if j=i then TripleDigits v-TripleDigits (Znth i xs 0) else 0)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hb:=Finset.mem_Ico.mp hj
    by_cases he:j=i
    · subst j
      rw[Znth_replace_Znth_Same 0 xs i v hi,if_pos rfl]
      omega
    · rw[Znth_replace_Znth_Diff 0 xs i j v hi hb (Ne.symm he),if_neg he,Int.add_zero]
  rw[he,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_Ico.mpr hi)]
  omega

def Move (xs:List Int) (i j:Int) : List Int := replace_Znth j (Znth j xs 0/3) (replace_Znth i (3*Znth i xs 0) xs)
def ValidState (xs:List Int) : Prop := 2≤Zlength xs ∧ Forall (fun x=>0≤x) xs

theorem move_length (xs:List Int) (i j:Int) : Zlength (Move xs i j)=Zlength xs := by
  unfold Move
  rw[Zlength_replace_Znth,Zlength_replace_Znth]

theorem move_read (xs:List Int) (i j k:Int) (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) (hk:0≤k ∧ k<Zlength xs) (hne:i≠j) :
    Znth k (Move xs i j) 0=if k=j then Znth j xs 0/3 else if k=i then 3*Znth i xs 0 else Znth k xs 0 := by
  have hlen:=Zlength_replace_Znth xs i (3*Znth i xs 0)
  unfold Move
  by_cases hkj:k=j
  · subst k
    rw[Znth_replace_Znth_Same 0 _ j _ (by omega),if_pos rfl]
  · rw[Znth_replace_Znth_Diff 0 _ j k _ (by omega) (by omega) (Ne.symm hkj),if_neg hkj]
    by_cases hki:k=i
    · subst k
      rw[Znth_replace_Znth_Same 0 xs i _ hi,if_pos rfl]
    · rw[Znth_replace_Znth_Diff 0 xs i k _ hi hk (Ne.symm hki),if_neg hki]

theorem move_valid (xs:List Int) (i j:Int) (hv:ValidState xs) (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) (hne:i≠j) : ValidState (Move xs i j) := by
  refine ⟨by rw[move_length];exact hv.1,?_⟩
  apply (Forall_Znth (fun x=>0≤x) 0 _).mpr
  intro k hk
  rw[move_length] at hk
  rw[move_read xs i j k hi hj hk hne]
  have hn:= (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2
  have hi':=hn i hi
  have hj':=hn j hj
  have hk':=hn k hk
  have hdiv:=Int.ediv_nonneg hj' (by omega : (0:Int)≤3)
  split_ifs <;> omega

theorem move_potential (xs:List Int) (i j:Int) (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) (hne:i≠j) :
    TriplePotential (Move xs i j)=TriplePotential xs+TripleDigits (3*Znth i xs 0)-TripleDigits (Znth i xs 0)+TripleDigits (Znth j xs 0/3)-TripleDigits (Znth j xs 0) := by
  have hlen:=Zlength_replace_Znth xs i (3*Znth i xs 0)
  unfold Move
  rw[potential_replace _ j _ (by omega),potential_replace xs i _ hi,Znth_replace_Znth_Diff 0 xs i j _ hi hj hne]

theorem digits_div_lower (x:Int) (hx:0≤x) : TripleDigits x-1≤TripleDigits (x/3) := by
  by_cases hz:x=0
  · rw[hz,digits_zero]
    have :=digits_nonneg (0/3)
    omega
  · rw[digits_div x (by omega)]

theorem move_min_lower (xs:List Int) (i j:Int) (hv:ValidState xs) (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) (hne:i≠j) :
    TripleMinDigits xs-1≤TripleMinDigits (Move xs i j) := by
  have hlen:=move_length xs i j
  have hvalid:=move_valid xs i j hv hi hj hne
  have hempty:Move xs i j≠[] := by intro he;rw[he] at hvalid;have :=hvalid.1;change 2≤(0:Int) at this;omega
  apply lower_min _ _ hempty
  intro x hx
  obtain ⟨k,hk,hread⟩:=Geo.mem_index (Move xs i j) x hx
  rw[hlen] at hk
  rw[move_read xs i j k hi hj hk hne] at hread
  have hmin:=min_le_member xs (Znth k xs 0) (Geo.nth_mem xs k hk)
  have hn:0≤Znth k xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2 k hk
  by_cases hkj:k=j
  · subst k
    rw[if_pos rfl] at hread
    rw[←hread]
    exact (by omega : TripleMinDigits xs-1≤TripleDigits (Znth j xs 0)-1) |>.trans (digits_div_lower _ hn)
  · rw[if_neg hkj] at hread
    by_cases hki:k=i
    · subst k
      rw[if_pos rfl] at hread
      have hm:=digits_monotone (Znth i xs 0) (3*Znth i xs 0) (by omega)
      rw[←hread]
      omega
    · rw[if_neg hki] at hread
      rw[←hread]
      omega

theorem move_rank_lower (xs:List Int) (i j:Int) (hv:ValidState xs) (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) (hne:i≠j) :
    TripleRank xs≤TripleRank (Move xs i j)+1 := by
  have hp:=move_potential xs i j hi hj hne
  have hm:=move_min_lower xs i j hv hi hj hne
  have hni:0≤Znth i xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2 i hi
  have hnj:0≤Znth j xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2 j hj
  have hdj:=digits_div_lower (Znth j xs 0) hnj
  unfold TripleRank
  by_cases hzero:Znth i xs 0=0
  · have hmin:=min_le_member xs (Znth i xs 0) (Geo.nth_mem xs i hi)
    rw[hzero,digits_zero] at hmin
    rw[hzero,Int.mul_zero,digits_zero] at hp
    have hm0:=min_nonneg xs
    have hm1:=min_nonneg (Move xs i j)
    omega
  · rw[digits_mul (Znth i xs 0) (by omega)] at hp
    omega

theorem step_preserves (xs ys:List Int) (hv:ValidState xs) (hs:TripleStep xs ys) : ValidState ys := by
  obtain ⟨i,j,hi,hj,hne,rfl⟩:=hs
  exact move_valid xs i j hv hi hj hne

theorem step_rank_lower (xs ys:List Int) (hv:ValidState xs) (hs:TripleStep xs ys) : TripleRank xs≤TripleRank ys+1 := by
  obtain ⟨i,j,hi,hj,hne,rfl⟩:=hs
  exact move_rank_lower xs i j hv hi hj hne

theorem uniform_zero_potential (xs:List Int) (hz:Forall (fun x=>x=0) xs) : TriplePotential xs=0 := by
  induction hz with
  | nil => rfl
  | @cons x xs hx ht ih =>
    change TripleDigits x+TriplePotential xs=0
    rw[hx,digits_zero,ih]
    rfl

theorem uniform_zero_rank (xs:List Int) (hz:Forall (fun x=>x=0) xs) : TripleRank xs=0 := by
  have hp:=uniform_zero_potential xs hz
  have hm:TripleMinDigits xs=0 := by
    cases xs with
    | nil => rfl
    | cons x xs =>
      have hx:x=0 := hz.mem (List.mem_cons.mpr (Or.inl rfl))
      have hh:=min_le_member (x::xs) x (List.mem_cons.mpr (Or.inl rfl))
      have hd:TripleDigits x=0 := hx ▸ digits_zero
      rw[hd] at hh
      have :=min_nonneg (x::xs)
      omega
  unfold TripleRank
  rw[hp,hm]
  rfl

theorem zero_potential_uniform (xs:List Int) (hn:Forall (fun x=>0≤x) xs) (hp:TriplePotential xs=0) : Forall (fun x=>x=0) xs := by
  induction xs with
  | nil => exact Forall.nil
  | cons x xs ih =>
    have hx:0≤x := hn.mem (List.mem_cons.mpr (Or.inl rfl))
    have htail:Forall (fun x=>0≤x) xs := Forall.iff_forall_mem.mpr (fun y hy=>hn.mem (List.mem_cons.mpr (Or.inr hy)))
    change TripleDigits x+TriplePotential xs=0 at hp
    have hdx:=digits_nonneg x
    have hpot:=potential_nonneg xs
    exact Forall.cons ((digits_eq_zero x hx).mp (by omega)) (ih htail (by omega))

theorem zero_rank_uniform (xs:List Int) (hv:ValidState xs) (hr:TripleRank xs=0) : Forall (fun x=>x=0) xs := by
  have hmin:=min_nonneg xs
  have hpot:=potential_nonneg xs
  unfold TripleRank at hr
  exact zero_potential_uniform xs hv.2 (by omega)

theorem positive_entry (xs:List Int) (hv:ValidState xs) (hr:0<TripleRank xs) :
    ∃j,(0≤j ∧ j<Zlength xs) ∧ 0<Znth j xs 0 := by
  by_contra hnone
  have hu:Forall (fun x=>x=0) xs := by
    apply (Forall_Znth (fun x=>x=0) 0 xs).mpr
    intro j hj
    have hn:0≤Znth j xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2 j hj
    by_contra hz
    exact hnone ⟨j,hj,by omega⟩
  have :=uniform_zero_rank xs hu
  omega

theorem one_step_descent (xs:List Int) (hv:ValidState xs) (hr:0<TripleRank xs) :
    ∃ys,TripleStep xs ys ∧ ValidState ys ∧ TripleRank ys=TripleRank xs-1 := by
  have hlen:=hv.1
  have hnon:xs≠[] := by intro he;rw[he] at hlen;change 2≤(0:Int) at hlen;omega
  have hminnon:=min_nonneg xs
  obtain ⟨x,hx,hmin⟩:=min_attained xs hnon
  obtain ⟨j,hj,hreadj⟩:=Geo.mem_index xs x hx
  have hnj:0≤Znth j xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2 j hj
  rw[←hreadj] at hmin
  by_cases hzero:TripleMinDigits xs=0
  · have hzj:Znth j xs 0=0 := (digits_eq_zero _ hnj).mp (by omega)
    obtain ⟨k,hk,hkpos⟩:=positive_entry xs hv hr
    have hne:j≠k := by intro he;rw[he] at hzj;omega
    have hstep:TripleStep xs (Move xs j k) := ⟨j,k,hj,hk,hne,rfl⟩
    refine ⟨Move xs j k,hstep,move_valid xs j k hv hj hk hne,?_⟩
    have hp:=move_potential xs j k hj hk hne
    rw[hzj,Int.mul_zero,digits_zero,digits_div (Znth k xs 0) hkpos] at hp
    have hread:=move_read xs j k j hj hk hj hne
    rw[if_neg hne,if_pos rfl,hzj,Int.mul_zero] at hread
    have hbound:0≤j ∧ j<Zlength (Move xs j k) := by rw[move_length];exact hj
    have hminle:=min_le_member (Move xs j k) (Znth j (Move xs j k) 0) (Geo.nth_mem _ j hbound)
    rw[hread,digits_zero] at hminle
    have hmnon:=min_nonneg (Move xs j k)
    unfold TripleRank
    omega
  · have hxpos:0<Znth j xs 0 := by
      by_contra hbad
      have hz:Znth j xs 0=0 := by omega
      rw[hz,digits_zero] at hmin
      omega
    let i:Int:=if j=0 then 1 else 0
    have hi:0≤i ∧ i<Zlength xs := by unfold i;split_ifs <;> omega
    have hne:i≠j := by unfold i;split_ifs <;> omega
    have hni:0≤Znth i xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hv.2 i hi
    have hmini:=min_le_member xs (Znth i xs 0) (Geo.nth_mem xs i hi)
    have hipos:0<Znth i xs 0 := by
      by_contra hbad
      have hz:Znth i xs 0=0 := by omega
      rw[hz,digits_zero] at hmini
      omega
    have hstep:TripleStep xs (Move xs i j) := ⟨i,j,hi,hj,hne,rfl⟩
    refine ⟨Move xs i j,hstep,move_valid xs i j hv hi hj hne,?_⟩
    have hp:=move_potential xs i j hi hj hne
    rw[digits_mul (Znth i xs 0) hipos,digits_div (Znth j xs 0) hxpos] at hp
    have hmlower:=move_min_lower xs i j hv hi hj hne
    have hbound:0≤j ∧ j<Zlength (Move xs i j) := by rw[move_length];exact hj
    have hmupper:=min_le_member (Move xs i j) (Znth j (Move xs i j) 0) (Geo.nth_mem _ j hbound)
    rw[move_read xs i j j hi hj hj hne,if_pos rfl,digits_div (Znth j xs 0) hxpos] at hmupper
    unfold TripleRank
    omega

theorem trace_nonnegative (xs:List Int) (moves:Int) (hn:1≤Zlength xs) (ht:TripleTrace xs moves) : 0≤moves := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  have hs:=Zlength_nonneg states
  by_contra hbad
  have hz:Zlength states=0 := by omega
  have hnil:states=[] := List.length_eq_zero_iff.mp (by change ((states.length:Int))=0 at hz;omega)
  rw[hnil] at hstart
  change ([]:List Int)=xs at hstart
  rw[←hstart] at hn
  change 1≤(0:Int) at hn
  omega

theorem uniform_trace_zero (xs:List Int) (hu:Forall (fun x=>x=0) xs) : TripleTrace xs 0 := by
  exact ⟨[xs],rfl,rfl,fun i hi=>False.elim (by omega),hu⟩

theorem trace_zero_uniform (xs:List Int) (ht:TripleTrace xs 0) : Forall (fun x=>x=0) xs := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  rw[hstart] at hend
  exact hend

theorem trace_cons (xs ys:List Int) (moves:Int) (hm:TripleStep xs ys)
    (hn:0≤moves) (ht:TripleTrace ys moves) : TripleTrace xs (moves+1) := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  refine ⟨xs::states,?_,rfl,?_,?_⟩
  · rw[Zlength_cons,hlen]
  · intro i hi
    by_cases hz:i=0
    · subst i
      rw[Znth0_cons,Znth_cons [] (0+1) xs states (by omega)]
      change TripleStep xs (Znth 0 states [])
      rw[hstart]
      exact hm
    · rw[Znth_cons [] i xs states (by omega),Znth_cons [] (i+1) xs states (by omega),Int.add_sub_cancel]
      have hh:=hsteps (i-1) (by omega)
      rw[Int.sub_add_cancel] at hh
      exact hh
  · rw[Znth_cons [] (moves+1) xs states (by omega),Int.add_sub_cancel]
    exact hend

theorem trace_uncons (xs:List Int) (moves:Int) (hm:0<moves) (ht:TripleTrace xs moves) :
    ∃ys,TripleStep xs ys ∧ TripleTrace ys (moves-1) := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  cases states with
  | nil => change (0:Int)=moves+1 at hlen;omega
  | cons first rest =>
    rw[Znth0_cons] at hstart
    subst first
    have hfirst:=hsteps 0 (by omega)
    rw[Znth0_cons,Znth_cons [] (0+1) xs rest (by omega)] at hfirst
    change TripleStep xs (Znth 0 rest []) at hfirst
    refine ⟨Znth 0 rest [],hfirst,rest,?_,rfl,?_,?_⟩
    · rw[Zlength_cons] at hlen
      omega
    · intro i hi
      have hh:=hsteps (i+1) (by omega)
      rw[Znth_cons [] (i+1) xs rest (by omega),Znth_cons [] (i+1+1) xs rest (by omega),Int.add_sub_cancel,Int.add_sub_cancel] at hh
      exact hh
    · rw[Znth_cons [] moves xs rest hm] at hend
      exact hend

theorem trace_realization (xs:List Int) (hs:ValidState xs) : TripleTrace xs (TripleRank xs) := by
  have aux:∀n:Nat,∀xs:List Int,ValidState xs→ (TripleRank xs).toNat=n→ TripleTrace xs (TripleRank xs) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ys hy he
      have hn:=rank_nonneg ys
      by_cases hz:TripleRank ys=0
      · rw[hz]
        exact uniform_trace_zero ys (zero_rank_uniform ys hy hz)
      · obtain ⟨zs,hm,hzstate,hcost⟩:=one_step_descent ys hy (by omega)
        have hzn:=rank_nonneg zs
        have hlt:(TripleRank zs).toNat<n := by omega
        have htrace:=ih (TripleRank zs).toNat hlt zs hzstate rfl
        have hh:=trace_cons ys zs (TripleRank zs) hm hzn htrace
        rw[show TripleRank zs+1=TripleRank ys by omega] at hh
        exact hh
  exact aux (TripleRank xs).toNat xs hs rfl

theorem trace_lower_bound (xs:List Int) (hs:ValidState xs) (moves:Int) (ht:TripleTrace xs moves) : TripleRank xs≤moves := by
  have aux:∀n:Nat,∀xs:List Int,ValidState xs→TripleTrace xs n→TripleRank xs≤n := by
    intro n
    induction n with
    | zero =>
      intro ys hy ht
      have hu:=trace_zero_uniform ys ht
      rw[uniform_zero_rank ys hu]
      omega
    | succ n ih =>
      intro ys hy ht
      have hpos:0<(n.succ:Int) := by omega
      obtain ⟨zs,hm,hrest⟩:=trace_uncons ys n.succ hpos ht
      rw[show (n.succ:Int)-1=(n:Int) by omega] at hrest
      have hbound:=ih zs (step_preserves ys zs hy hm) hrest
      have hstep:=step_rank_lower ys zs hy hm
      omega
  have hm:=trace_nonnegative xs moves (by have :=hs.1;omega) ht
  have hh:=aux moves.toNat xs hs (by rw[Int.toNat_of_nonneg hm];exact ht)
  rw[Int.toNat_of_nonneg hm] at hh
  exact hh

theorem range_length (l r:Int) (h:l≤r) : Zlength (SumLib.Zrange l r)=r-l := by
  have aux:∀n:Nat,∀a:Int,Zlength (SumLib.Zrange_aux a n)=n := by
    intro n
    induction n with
    | zero => intro a;rfl
    | succ n ih =>
      intro a
      rw[SumLib.Zrange_aux,Zlength_cons,ih]
      omega
  rw[SumLib.Zrange,aux,Int.toNat_of_nonneg (by omega : 0≤r-l)]

theorem range_valid (l r:Int) (hl:1≤l) (hr:l<r) : ValidState (SumLib.Zrange l (r+1)) := by
  refine ⟨by rw[range_length l (r+1) (by omega)];omega,?_⟩
  apply Forall.iff_forall_mem.mpr
  intro x hx
  have :=(SumLib.In_Zrange l (r+1) x).mpr hx
  omega

theorem range_rank (l r:Int) (hl:1≤l) (hr:l<r) :
    TripleRank (SumLib.Zrange l (r+1))=TripleDigits l+SumLib.sum (fun i=>l≤i ∧ i<r+1) TripleDigits := by
  have hm:TripleMinDigits (SumLib.Zrange l (r+1))=TripleDigits l := by
    have hmem:l∈SumLib.Zrange l (r+1) := (SumLib.In_Zrange l (r+1) l).mp (by omega)
    have hu:=min_le_member _ l hmem
    have hne:SumLib.Zrange l (r+1)≠[] := by intro he;rw[he] at hmem;cases hmem
    have hlower:=lower_min (SumLib.Zrange l (r+1)) (TripleDigits l) hne (by
      intro x hx
      have :=(SumLib.In_Zrange l (r+1) x).mpr hx
      exact digits_monotone l x (by omega))
    omega
  unfold TripleRank TriplePotential
  rw[hm,SumLib.sum_range_unfold,List.foldr_map]
  omega

theorem optimal (l r:Int) (hl:1≤l) (hr:l<r) : Spec l r (TripleRank (SumLib.Zrange l (r+1))) := by
  have hv:=range_valid l r hl hr
  exact ⟨⟨rank_nonneg _,trace_realization _ hv⟩,fun q h=>trace_lower_bound _ hv q h.2⟩

theorem tables_digits (fvs pres:List Int) (ht:TripleTablesBridge fvs pres) (i:Int) (hi:0≤i ∧ i<200005) :
    Znth i fvs 0=TripleDigits i := by
  have aux:∀n:Nat,(n:Int)<200005→Znth (n:Int) fvs 0=TripleDigits n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases hz:n=0
      · subst n
        exact ht.2.2.1.trans digits_zero.symm
      · have hpos:0<(n:Int) := by omega
        have hq:0≤(n:Int)/3 ∧ (n:Int)/3<(n:Int) := by omega
        have hh:=ih ((n:Int)/3).toNat (by omega) (by omega)
        rw[Int.toNat_of_nonneg hq.1] at hh
        have he:=ht.2.2.2.2.1 n (by omega)
        rw[he,hh,←digits_step n hpos]
  have hh:=aux i.toNat (by omega)
  rw[Int.toNat_of_nonneg hi.1] at hh
  exact hh

theorem tables_prefix_sum (fvs pres:List Int) (ht:TripleTablesBridge fvs pres) (i:Int) (hi:0≤i ∧ i<200005) :
    Znth i pres 0=SumLib.sum (fun j:Int=>1≤j ∧ j<i+1) TripleDigits := by
  have aux:∀n:Nat,(n:Int)<200005→Znth (n:Int) pres 0=SumLib.sum (fun j:Int=>1≤j ∧ j<(n:Int)+1) TripleDigits := by
    intro n
    induction n with
    | zero =>
      intro _
      exact ht.2.2.2.1.trans (SumLib.sum_Z_range_empty 1 (((0:Nat):Int)+1) TripleDigits (by omega)).symm
    | succ n ih =>
      intro hn
      have he:=ht.2.2.2.2.2 n.succ (by omega)
      rw[show (n.succ:Int)-1=(n:Int) by omega,ih (by omega),tables_digits fvs pres ht n.succ (by omega)] at he
      rw[he,show (n.succ:Int)=(n:Int)+1 by omega,SumLib.sum_Z_range_extend_right 1 ((n:Int)+1) TripleDigits (by omega)]
  have hh:=aux i.toNat (by omega)
  rw[Int.toNat_of_nonneg hi.1] at hh
  exact hh

theorem tables_closed_form (fvs pres:List Int) (ht:TripleTablesBridge fvs pres) : TripleClosedFormBridge fvs pres := by
  intro l r hb
  have hf:=tables_digits fvs pres ht l (by omega)
  have hl:=tables_prefix_sum fvs pres ht l (by omega)
  have hr:=tables_prefix_sum fvs pres ht r (by omega)
  have hsplit:=SumLib.sum_Z_range_split 1 (l+1) (r+1) TripleDigits (by omega)
  have hcons:=SumLib.sum_Z_range_cons l (r+1) TripleDigits (by omega)
  have he:2*Znth l fvs 0+(Znth r pres 0-Znth l pres 0)=TripleRank (SumLib.Zrange l (r+1)) := by
    rw[hf,hr,hl,range_rank l r (by omega) (by omega)]
    omega
  rw[he]
  exact optimal l r (by omega) (by omega)

theorem tables_initial : TripleTablesPrefix [0] [0] 1 := by
  refine ⟨rfl,rfl,by omega,rfl,rfl,?_,?_,?_,?_⟩
  · intro i hi
    have he:i=0 := by omega
    subst i
    change 0≤(0:Int) ∧ (0:Int)≤0
    omega
  · intro i hi
    have he:i=0 := by omega
    subst i
    change 0≤(0:Int) ∧ (0:Int)≤200005*0
    omega
  · intro i hi;omega
  · intro i hi;omega

theorem tables_snoc (fvs pres:List Int) (n:Int) (ht:TripleTablesPrefix fvs pres n) (hn:n<200005) :
    TripleTablesPrefix (fvs++[Znth (n/3) fvs 0+1]) (pres++[Znth (n-1) pres 0+(Znth (n/3) fvs 0+1)]) (n+1) := by
  obtain ⟨hlf,hlp,hnb,hf0,hp0,hfb,hpb,hfr,hpr⟩:=ht
  have hq:0≤n/3 ∧ n/3<n := by omega
  have hprev:0≤n-1 ∧ n-1<n := by omega
  have hfv:=hfb (n/3) hq
  have hpv:=hpb (n-1) hprev
  have hflast:Znth n (fvs++[Znth (n/3) fvs 0+1]) 0=Znth (n/3) fvs 0+1 := by rw[←hlf];exact Wood.append_last _ _ _
  have hplast:Znth n (pres++[Znth (n-1) pres 0+(Znth (n/3) fvs 0+1)]) 0=Znth (n-1) pres 0+(Znth (n/3) fvs 0+1) := by rw[←hlp];exact Wood.append_last _ _ _
  refine ⟨?_,?_,by omega,?_,?_,?_,?_,?_,?_⟩
  · rw[Zlength_app,hlf];rfl
  · rw[Zlength_app,hlp];rfl
  · rw[Wood.append_read fvs _ 0 0 (by omega)];exact hf0
  · rw[Wood.append_read pres _ 0 0 (by omega)];exact hp0
  · intro i hi
    by_cases he:i=n
    · subst i;rw[hflast];omega
    · rw[Wood.append_read fvs _ 0 i (by omega)];exact hfb i (by omega)
  · intro i hi
    by_cases he:i=n
    · subst i;rw[hplast];omega
    · rw[Wood.append_read pres _ 0 i (by omega)];exact hpb i (by omega)
  · intro i hi
    have hqi:0≤i/3 ∧ i/3<n := by omega
    rw[Wood.append_read fvs _ 0 (i/3) (by omega)]
    by_cases he:i=n
    · subst i;exact hflast
    · rw[Wood.append_read fvs _ 0 i (by omega)];exact hfr i (by omega)
  · intro i hi
    rw[Wood.append_read pres _ 0 (i-1) (by omega)]
    by_cases he:i=n
    · subst i;rw[hplast,hflast]
    · rw[Wood.append_read pres _ 0 i (by omega),Wood.append_read fvs _ 0 i (by omega)]
      exact hpr i (by omega)

theorem tables_full (fvs pres:List Int) (ht:TripleTablesPrefix fvs pres 200005) : TripleTablesBridge fvs pres :=
  ⟨ht.1,ht.2.1,ht.2.2.2.1,ht.2.2.2.2.1,ht.2.2.2.2.2.2.2.1,ht.2.2.2.2.2.2.2.2⟩

theorem outputs_initial (ls rs:List Int) : TripleOutputsPrefix ls rs [] 0 :=
  ⟨rfl,fun i hi=>False.elim (by omega)⟩

theorem outputs_snoc (ls rs outs:List Int) (n value:Int) (ht:TripleOutputsPrefix ls rs outs n)
    (hs:Spec (Znth n ls 0) (Znth n rs 0) value) : TripleOutputsPrefix ls rs (outs++[value]) (n+1) := by
  refine ⟨by rw[Zlength_app,ht.1];rfl,?_⟩
  intro i hi
  by_cases he:i=n
  · subst i
    have hh:Znth n (outs++[value]) 0=value := by rw[←ht.1];exact Wood.append_last _ _ _
    rw[hh]
    exact hs
  · rw[Wood.append_read outs [value] 0 i (by rw[ht.1];omega)]
    exact ht.2 i (by omega)

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P034_1999E_triple_operations_lib
