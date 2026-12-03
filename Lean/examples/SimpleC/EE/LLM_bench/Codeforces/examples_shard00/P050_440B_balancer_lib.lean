import SimpleC.SL.LeanPrinterPrelude
import SumLib.ZRange
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib
open AUXLib
open scoped BigOperators
namespace Fishing
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P061_2042C_competitive_fishing_lib (range_finset_sum)
end Fishing
namespace Wood
export SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P044_545C_woodcutters_lib (slice_snoc append_read append_last)
end Wood

def OneAdjacentMatchMove (before after:List Int) : Prop := ∃i, (0≤i ∧ i<Zlength before-1) ∧
  ((0<Znth i before 0 ∧ after=replace_Znth (i+1) (Znth (i+1) before 0+1) (replace_Znth i (Znth i before 0-1) before)) ∨
   (0<Znth (i+1) before 0 ∧ after=replace_Znth i (Znth i before 0+1) (replace_Znth (i+1) (Znth (i+1) before 0-1) before)))

def BalanceTrace (a:List Int) (moves:Int) : Prop := ∃states:List (List Int),
  Zlength states=moves+1 ∧ Znth 0 states []=a ∧
  (∀i,0≤i ∧ i<moves→ OneAdjacentMatchMove (Znth i states []) (Znth (i+1) states [])) ∧
  ∃target,Forall (fun x=>x=target) (Znth moves states [])

def Pre (a:List Int) : Prop := (1≤Zlength a ∧ Zlength a≤50000) ∧
  Forall (fun x=>0≤x ∧ x≤1000000000) a ∧ Zlength a ∣ sum a

def Spec (a:List Int) (out:Int) : Prop := BalanceTrace a out ∧ ∀moves,BalanceTrace a moves→ out≤moves

def PrefixImbalance (a:List Int) (upto:Int) : Int := sum (sublist 0 upto a)-upto*(sum a/Zlength a)
noncomputable def PrefixTransportCost (a:List Int) (edges:Int) : Int :=
  SumLib.sum (fun k:Int=>0≤k ∧ k<edges) (fun k=>|PrefixImbalance a (k+1)|)
noncomputable def Cost (a:List Int) : Int := PrefixTransportCost a (Zlength a-1)
def BalancedState (a:List Int) : Prop := 1≤Zlength a ∧ Forall (fun x=>0≤x) a ∧ Zlength a ∣ sum a

theorem prefix_sum_step (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs) :
    sum (sublist 0 (i+1) xs)=sum (sublist 0 i xs)+Znth i xs 0 := by
  rw[Wood.slice_snoc xs 0 i hi,sum_app]
  change _+(Znth i xs 0+0)=_
  omega

theorem prefix_zero (xs:List Int) : PrefixImbalance xs 0=0 := by
  unfold PrefixImbalance
  rw[Zsublist_nil xs 0 0 (by omega)]
  change (0:Int)-0*(sum xs/Zlength xs)=0
  omega

theorem prefix_step (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs) :
    PrefixImbalance xs (i+1)=PrefixImbalance xs i+Znth i xs 0-sum xs/Zlength xs := by
  unfold PrefixImbalance
  rw[prefix_sum_step xs i hi]
  ring

theorem prefix_full (xs:List Int) (hd:Zlength xs ∣ sum xs) : PrefixImbalance xs (Zlength xs)=0 := by
  unfold PrefixImbalance
  rw[sublist_self xs (Zlength xs) rfl,Int.mul_ediv_cancel' hd]
  omega

theorem prefix_cost_step (xs:List Int) (i:Int) (hi:0≤i) :
    PrefixTransportCost xs (i+1)=PrefixTransportCost xs i+|PrefixImbalance xs (i+1)| :=
  SumLib.sum_Z_range_extend_right 0 i _ hi

theorem prefix_cost_zero (xs:List Int) : PrefixTransportCost xs 0=0 :=
  SumLib.sum_Z_range_empty 0 0 _ (by omega)

theorem prefix_as_sum (xs:List Int) (k:Int) (hk:0≤k ∧ k≤Zlength xs) :
    sum (sublist 0 k xs)=∑j∈Finset.Ico 0 k,Znth j xs 0 := by
  rw[SumLib.list_sum_sublist_as_Z_range_sum xs 0 k (by omega) hk.2,Fishing.range_finset_sum]

theorem replace_read (xs:List Int) (i j v:Int) (hi:0≤i ∧ i<Zlength xs) (hj:0≤j ∧ j<Zlength xs) :
    Znth j (replace_Znth i v xs) 0=Znth j xs 0+(if j=i then v-Znth i xs 0 else 0) := by
  by_cases he:j=i
  · subst j
    rw[Znth_replace_Znth_Same 0 xs i v hi,if_pos rfl]
    omega
  · rw[Znth_replace_Znth_Diff 0 xs i j v hi hj (Ne.symm he),if_neg he,Int.add_zero]

theorem prefix_replace (xs:List Int) (i v k:Int) (hi:0≤i ∧ i<Zlength xs) (hk:0≤k ∧ k≤Zlength xs) :
    sum (sublist 0 k (replace_Znth i v xs))=sum (sublist 0 k xs)+(if i<k then v-Znth i xs 0 else 0) := by
  have hlen:=Zlength_replace_Znth xs i v
  rw[prefix_as_sum _ k (by omega),prefix_as_sum xs k hk]
  have he:(∑j∈Finset.Ico 0 k,Znth j (replace_Znth i v xs) 0)=
      ∑j∈Finset.Ico 0 k,(Znth j xs 0+if j=i then v-Znth i xs 0 else 0) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact replace_read xs i j v hi (by have :=Finset.mem_Ico.mp hj;omega)
  rw[he,Finset.sum_add_distrib,Finset.sum_ite_eq']
  have hm:i∈Finset.Ico 0 k ↔ i<k := by simp only[Finset.mem_Ico];omega
  simp only[hm]

theorem sum_replace (xs:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength xs) :
    sum (replace_Znth i v xs)=sum xs+v-Znth i xs 0 := by
  have hp:=prefix_replace xs i v (Zlength xs) hi ⟨Zlength_nonneg xs,le_refl _⟩
  rw[sublist_self xs (Zlength xs) rfl,sublist_self (replace_Znth i v xs) (Zlength xs) (Zlength_replace_Znth xs i v).symm,if_pos hi.2] at hp
  omega

def MoveRight (xs:List Int) (i:Int) : List Int := replace_Znth (i+1) (Znth (i+1) xs 0+1) (replace_Znth i (Znth i xs 0-1) xs)
def MoveLeft (xs:List Int) (i:Int) : List Int := replace_Znth i (Znth i xs 0+1) (replace_Znth (i+1) (Znth (i+1) xs 0-1) xs)

theorem right_length (xs:List Int) (i:Int) : Zlength (MoveRight xs i)=Zlength xs := by
  unfold MoveRight
  rw[Zlength_replace_Znth,Zlength_replace_Znth]

theorem left_length (xs:List Int) (i:Int) : Zlength (MoveLeft xs i)=Zlength xs := by
  unfold MoveLeft
  rw[Zlength_replace_Znth,Zlength_replace_Znth]

theorem right_sum (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs-1) : sum (MoveRight xs i)=sum xs := by
  have hlen:=Zlength_replace_Znth xs i (Znth i xs 0-1)
  unfold MoveRight
  rw[sum_replace _ (i+1) _ (by omega),sum_replace xs i _ (by omega),Znth_replace_Znth_Diff 0 xs i (i+1) _ (by omega) (by omega) (by omega)]
  omega

theorem left_sum (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs-1) : sum (MoveLeft xs i)=sum xs := by
  have hlen:=Zlength_replace_Znth xs (i+1) (Znth (i+1) xs 0-1)
  unfold MoveLeft
  rw[sum_replace _ i _ (by omega),sum_replace xs (i+1) _ (by omega),Znth_replace_Znth_Diff 0 xs (i+1) i _ (by omega) (by omega) (by omega)]
  omega

theorem right_prefix (xs:List Int) (i k:Int) (hi:0≤i ∧ i<Zlength xs-1) (hk:0≤k ∧ k≤Zlength xs) :
    PrefixImbalance (MoveRight xs i) k=PrefixImbalance xs k-(if k=i+1 then 1 else 0) := by
  have hlen:=Zlength_replace_Znth xs i (Znth i xs 0-1)
  unfold PrefixImbalance
  rw[right_sum xs i hi,right_length]
  unfold MoveRight
  rw[prefix_replace _ (i+1) _ k (by omega) (by omega),prefix_replace xs i _ k (by omega) hk,Znth_replace_Znth_Diff 0 xs i (i+1) _ (by omega) (by omega) (by omega)]
  split_ifs <;> omega

theorem left_prefix (xs:List Int) (i k:Int) (hi:0≤i ∧ i<Zlength xs-1) (hk:0≤k ∧ k≤Zlength xs) :
    PrefixImbalance (MoveLeft xs i) k=PrefixImbalance xs k+(if k=i+1 then 1 else 0) := by
  have hlen:=Zlength_replace_Znth xs (i+1) (Znth (i+1) xs 0-1)
  unfold PrefixImbalance
  rw[left_sum xs i hi,left_length]
  unfold MoveLeft
  rw[prefix_replace _ i _ k (by omega) (by omega),prefix_replace xs (i+1) _ k (by omega) hk,Znth_replace_Znth_Diff 0 xs (i+1) i _ (by omega) (by omega) (by omega)]
  split_ifs <;> omega

theorem cost_nonneg (xs:List Int) : 0≤Cost xs := by
  unfold Cost PrefixTransportCost
  rw[Fishing.range_finset_sum]
  exact Finset.sum_nonneg (fun _ _=>abs_nonneg _)

theorem sum_single_delta (f g:Int→Int) (n i delta:Int) (hi:0≤i ∧ i<n)
    (he:∀j,0≤j ∧ j<n→ g j=f j+(if j=i then delta else 0)) :
    (∑j∈Finset.Ico 0 n,g j)=(∑j∈Finset.Ico 0 n,f j)+delta := by
  have hh:(∑j∈Finset.Ico 0 n,g j)=∑j∈Finset.Ico 0 n,(f j+(if j=i then delta else 0)) :=
    Finset.sum_congr rfl (fun j hj=>he j (Finset.mem_Ico.mp hj))
  rw[hh,Finset.sum_add_distrib,Finset.sum_ite_eq',if_pos (Finset.mem_Ico.mpr hi)]

theorem right_cost (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs-1) :
    Cost (MoveRight xs i)=Cost xs+|PrefixImbalance xs (i+1)-1|-|PrefixImbalance xs (i+1)| := by
  unfold Cost PrefixTransportCost
  rw[right_length,Fishing.range_finset_sum,Fishing.range_finset_sum]
  have he:∀j,0≤j ∧ j<Zlength xs-1→ |PrefixImbalance (MoveRight xs i) (j+1)|=
      |PrefixImbalance xs (j+1)|+(if j=i then |PrefixImbalance xs (i+1)-1|-|PrefixImbalance xs (i+1)| else 0) := by
    intro j hj
    rw[right_prefix xs i (j+1) hi (by omega)]
    by_cases hji:j=i
    · subst j
      rw[if_pos rfl,if_pos rfl]
      omega
    · rw[if_neg hji,if_neg (by omega),Int.sub_zero,Int.add_zero]
  have hh:=sum_single_delta _ _ _ i _ hi he
  omega

theorem left_cost (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs-1) :
    Cost (MoveLeft xs i)=Cost xs+|PrefixImbalance xs (i+1)+1|-|PrefixImbalance xs (i+1)| := by
  unfold Cost PrefixTransportCost
  rw[left_length,Fishing.range_finset_sum,Fishing.range_finset_sum]
  have he:∀j,0≤j ∧ j<Zlength xs-1→ |PrefixImbalance (MoveLeft xs i) (j+1)|=
      |PrefixImbalance xs (j+1)|+(if j=i then |PrefixImbalance xs (i+1)+1|-|PrefixImbalance xs (i+1)| else 0) := by
    intro j hj
    rw[left_prefix xs i (j+1) hi (by omega)]
    by_cases hji:j=i
    · subst j
      rw[if_pos rfl,if_pos rfl]
      omega
    · rw[if_neg hji,if_neg (by omega),Int.add_zero,Int.add_zero]
  have hh:=sum_single_delta _ _ _ i _ hi he
  omega

theorem replace_nonnegative (xs:List Int) (i v:Int) (hi:0≤i ∧ i<Zlength xs)
    (hn:Forall (fun x=>0≤x) xs) (hv:0≤v) : Forall (fun x=>0≤x) (replace_Znth i v xs) := by
  apply (Forall_Znth (fun x=>0≤x) 0 _).mpr
  intro j hj
  have hb:0≤j ∧ j<Zlength xs := by rw[Zlength_replace_Znth] at hj;exact hj
  by_cases he:j=i
  · subst j
    rw[Znth_replace_Znth_Same 0 xs i v hi]
    exact hv
  · rw[Znth_replace_Znth_Diff 0 xs i j v hi hb (Ne.symm he)]
    exact (Forall_Znth (fun x=>0≤x) 0 xs).mp hn j hb

theorem move_preserves (xs ys:List Int) (hs:BalancedState xs) (hm:OneAdjacentMatchMove xs ys) : BalancedState ys := by
  obtain ⟨i,hi,hm⟩:=hm
  have hbound:0≤i ∧ i<Zlength xs := by omega
  have hbound':0≤i+1 ∧ i+1<Zlength xs := by omega
  have hval:0≤Znth i xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hs.2.1 i hbound
  have hval':0≤Znth (i+1) xs 0 := (Forall_Znth (fun x=>0≤x) 0 xs).mp hs.2.1 (i+1) hbound'
  rcases hm with ⟨hsource,rfl⟩|⟨hsource,rfl⟩
  · change BalancedState (MoveRight xs i)
    refine ⟨by rw[right_length];exact hs.1,?_,by rw[right_length,right_sum xs i hi];exact hs.2.2⟩
    have hlen:=Zlength_replace_Znth xs i (Znth i xs 0-1)
    exact replace_nonnegative _ (i+1) _ (by omega) (replace_nonnegative xs i _ hbound hs.2.1 (by omega)) (by omega)
  · change BalancedState (MoveLeft xs i)
    refine ⟨by rw[left_length];exact hs.1,?_,by rw[left_length,left_sum xs i hi];exact hs.2.2⟩
    have hlen:=Zlength_replace_Znth xs (i+1) (Znth (i+1) xs 0-1)
    exact replace_nonnegative _ i _ (by omega) (replace_nonnegative xs (i+1) _ hbound' hs.2.1 (by omega)) (by omega)

theorem move_cost_lower (xs ys:List Int) (hm:OneAdjacentMatchMove xs ys) : Cost xs≤Cost ys+1 := by
  obtain ⟨i,hi,hm⟩:=hm
  rcases hm with ⟨_,rfl⟩|⟨_,rfl⟩
  · change Cost xs≤Cost (MoveRight xs i)+1
    rw[right_cost xs i hi]
    have hh:=abs_add_le (PrefixImbalance xs (i+1)-1) (1:Int)
    rw[Int.sub_add_cancel] at hh
    norm_num only[abs_one] at hh
    omega
  · change Cost xs≤Cost (MoveLeft xs i)+1
    rw[left_cost xs i hi]
    have hh:=abs_add_le (PrefixImbalance xs (i+1)+1) (-1:Int)
    have he:PrefixImbalance xs (i+1)+1+(-1)=PrefixImbalance xs (i+1) := by omega
    rw[he,abs_neg,abs_one] at hh
    omega

theorem prefix_abs_le_cost (xs:List Int) (i:Int) (hi:0≤i ∧ i<Zlength xs-1) : |PrefixImbalance xs (i+1)|≤Cost xs := by
  unfold Cost PrefixTransportCost
  rw[Fishing.range_finset_sum]
  exact Finset.single_le_sum (f:=fun k:Int=>|PrefixImbalance xs (k+1)|) (fun _ _=>abs_nonneg _) (Finset.mem_Ico.mpr hi)

theorem zero_cost_uniform (xs:List Int) (hs:BalancedState xs) (hc:Cost xs=0) :
    Forall (fun x=>x=sum xs/Zlength xs) xs := by
  have hp:∀k,0≤k ∧ k≤Zlength xs→PrefixImbalance xs k=0 := by
    intro k hk
    by_cases hz:k=0
    · rw[hz,prefix_zero]
    by_cases he:k=Zlength xs
    · rw[he,prefix_full xs hs.2.2]
    have hb:=prefix_abs_le_cost xs (k-1) (by omega)
    rw[show k-1+1=k by omega,hc] at hb
    exact abs_eq_zero.mp (le_antisymm hb (abs_nonneg _))
  apply (Forall_Znth (fun x=>x=sum xs/Zlength xs) 0 xs).mpr
  intro i hi
  have hh:=prefix_step xs i hi
  rw[hp i (by omega),hp (i+1) (by omega)] at hh
  omega

theorem nonnegative_sum (xs:List Int) (hn:Forall (fun x=>0≤x) xs) : 0≤sum xs := by
  rw[SumLib.list_sum_as_Z_range_sum,Fishing.range_finset_sum]
  apply Finset.sum_nonneg
  intro i hi
  exact (Forall_Znth (fun x=>0≤x) 0 xs).mp hn i (Finset.mem_Ico.mp hi)

theorem positive_cost_nonzero_prefix (xs:List Int) (hc:0<Cost xs) :
    ∃i,(0≤i ∧ i<Zlength xs-1) ∧ PrefixImbalance xs (i+1)≠0 := by
  by_contra hn
  have hz:Cost xs=0 := by
    unfold Cost PrefixTransportCost
    rw[Fishing.range_finset_sum]
    apply Finset.sum_eq_zero
    intro i hi
    have hb:=Finset.mem_Ico.mp hi
    have hp:PrefixImbalance xs (i+1)=0 := by
      by_contra hne
      exact hn ⟨i,hb,hne⟩
    rw[hp,abs_zero]
  omega

theorem one_step_descent (xs:List Int) (hs:BalancedState xs) (hc:0<Cost xs) :
    ∃ys,OneAdjacentMatchMove xs ys ∧ BalancedState ys ∧ Cost ys=Cost xs-1 := by
  classical
  have hmean:0≤sum xs/Zlength xs := Int.ediv_nonneg (nonnegative_sum xs hs.2.1) (by have :=hs.1;omega)
  let pos:=(Finset.Ico 0 (Zlength xs-1)).filter (fun i=>0<PrefixImbalance xs (i+1))
  by_cases hp:pos.Nonempty
  · let i:=pos.min' hp
    have hm:i∈pos := Finset.min'_mem pos hp
    have hh:=Finset.mem_filter.mp hm
    have hi:=Finset.mem_Ico.mp hh.1
    have hpos:=hh.2
    have hprev:PrefixImbalance xs i≤0 := by
      by_cases hz:i=0
      · rw[hz,prefix_zero]
      · by_contra hbad
        have hm':i-1∈pos := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),by rw[show i-1+1=i by omega];omega⟩
        have hmin:=Finset.min'_le pos (i-1) hm'
        omega
    have hrec:=prefix_step xs i (by omega)
    have hsource:0<Znth i xs 0 := by omega
    have hmove:OneAdjacentMatchMove xs (MoveRight xs i) := ⟨i,hi,Or.inl ⟨hsource,rfl⟩⟩
    refine ⟨MoveRight xs i,hmove,move_preserves xs _ hs hmove,?_⟩
    rw[right_cost xs i hi,abs_of_nonneg (by omega : 0≤PrefixImbalance xs (i+1)-1),abs_of_nonneg (by omega : 0≤PrefixImbalance xs (i+1))]
    omega
  · obtain ⟨j,hj,hne⟩:=positive_cost_nonzero_prefix xs hc
    have hneg:PrefixImbalance xs (j+1)<0 := by
      by_contra hbad
      exact hp ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hj,by omega⟩⟩
    let neg:=(Finset.Ico 0 (Zlength xs-1)).filter (fun i=>PrefixImbalance xs (i+1)<0)
    have hn:neg.Nonempty := ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr hj,hneg⟩⟩
    let i:=neg.max' hn
    have hm:i∈neg := Finset.max'_mem neg hn
    have hh:=Finset.mem_filter.mp hm
    have hi:=Finset.mem_Ico.mp hh.1
    have hneg':=hh.2
    have hnext:0≤PrefixImbalance xs (i+2) := by
      by_cases he:i+2=Zlength xs
      · rw[he,prefix_full xs hs.2.2]
      · by_contra hbad
        have hm':i+1∈neg := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),by rw[show i+1+1=i+2 by omega];omega⟩
        have hmax:=Finset.le_max' neg (i+1) hm'
        omega
    have hrec:=prefix_step xs (i+1) (by omega)
    rw[show i+1+1=i+2 by omega] at hrec
    have hsource:0<Znth (i+1) xs 0 := by omega
    have hmove:OneAdjacentMatchMove xs (MoveLeft xs i) := ⟨i,hi,Or.inr ⟨hsource,rfl⟩⟩
    refine ⟨MoveLeft xs i,hmove,move_preserves xs _ hs hmove,?_⟩
    rw[left_cost xs i hi,abs_of_nonpos (by omega : PrefixImbalance xs (i+1)+1≤0),abs_of_nonpos (by omega : PrefixImbalance xs (i+1)≤0)]
    omega

theorem uniform_sum (xs:List Int) (target:Int) (hu:Forall (fun x=>x=target) xs) : sum xs=Zlength xs*target := by
  induction xs with
  | nil => change (0:Int)=0*target;omega
  | cons x xs ih =>
    have hx:x=target := hu.mem (List.mem_cons.mpr (Or.inl rfl))
    have hrest:Forall (fun x=>x=target) xs := Forall.iff_forall_mem.mpr (fun y hy=>hu.mem (List.mem_cons.mpr (Or.inr hy)))
    have hh:=ih hrest
    rw[Zlength_cons]
    change x+sum xs=(Zlength xs+1)*target
    rw[hx,hh]
    ring

theorem uniform_cost_zero (xs:List Int) (hn:1≤Zlength xs) (target:Int) (hu:Forall (fun x=>x=target) xs) : Cost xs=0 := by
  have hsum:=uniform_sum xs target hu
  have hmean:sum xs/Zlength xs=target := by rw[hsum,Int.mul_ediv_cancel_left target (by omega)]
  have hprefix:∀k:Nat,(k:Int)≤Zlength xs→PrefixImbalance xs k=0 := by
    intro k
    induction k with
    | zero => intro _;exact prefix_zero xs
    | succ k ih =>
      intro hk
      have hh:=prefix_step xs k (by omega)
      have hx:Znth (k:Int) xs 0=target := (Forall_Znth (fun x=>x=target) 0 xs).mp hu k (by omega)
      rw[ih (by omega),hx,hmean] at hh
      have he:(k.succ:Int)=(k:Int)+1 := by omega
      rw[he]
      omega
  unfold Cost PrefixTransportCost
  rw[Fishing.range_finset_sum]
  apply Finset.sum_eq_zero
  intro i hi
  have hb:=Finset.mem_Ico.mp hi
  have hh:=hprefix (i+1).toNat (by omega)
  rw[Int.toNat_of_nonneg (by omega : 0≤i+1)] at hh
  rw[hh,abs_zero]

theorem trace_nonnegative (xs:List Int) (moves:Int) (hn:1≤Zlength xs) (ht:BalanceTrace xs moves) : 0≤moves := by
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

theorem uniform_trace_zero (xs:List Int) (target:Int) (hu:Forall (fun x=>x=target) xs) : BalanceTrace xs 0 := by
  refine ⟨[xs],rfl,rfl,fun i hi=>False.elim (by omega),target,?_⟩
  exact hu

theorem trace_zero_uniform (xs:List Int) (ht:BalanceTrace xs 0) : ∃target,Forall (fun x=>x=target) xs := by
  obtain ⟨states,hlen,hstart,hsteps,target,hend⟩:=ht
  rw[hstart] at hend
  exact ⟨target,hend⟩

theorem trace_cons (xs ys:List Int) (moves:Int) (hm:OneAdjacentMatchMove xs ys)
    (hn:0≤moves) (ht:BalanceTrace ys moves) : BalanceTrace xs (moves+1) := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  refine ⟨xs::states,?_,rfl,?_,?_⟩
  · rw[Zlength_cons,hlen]
  · intro i hi
    by_cases hz:i=0
    · subst i
      rw[Znth0_cons,Znth_cons [] (0+1) xs states (by omega)]
      change OneAdjacentMatchMove xs (Znth 0 states [])
      rw[hstart]
      exact hm
    · rw[Znth_cons [] i xs states (by omega),Znth_cons [] (i+1) xs states (by omega),Int.add_sub_cancel]
      have hh:=hsteps (i-1) (by omega)
      rw[Int.sub_add_cancel] at hh
      exact hh
  · rw[Znth_cons [] (moves+1) xs states (by omega),Int.add_sub_cancel]
    exact hend

theorem trace_uncons (xs:List Int) (moves:Int) (hm:0<moves) (ht:BalanceTrace xs moves) :
    ∃ys,OneAdjacentMatchMove xs ys ∧ BalanceTrace ys (moves-1) := by
  obtain ⟨states,hlen,hstart,hsteps,hend⟩:=ht
  cases states with
  | nil => change (0:Int)=moves+1 at hlen;omega
  | cons first rest =>
    rw[Znth0_cons] at hstart
    subst first
    have hfirst:=hsteps 0 (by omega)
    rw[Znth0_cons,Znth_cons [] (0+1) xs rest (by omega)] at hfirst
    change OneAdjacentMatchMove xs (Znth 0 rest []) at hfirst
    refine ⟨Znth 0 rest [],hfirst,rest,?_,rfl,?_,?_⟩
    · rw[Zlength_cons] at hlen
      omega
    · intro i hi
      have hh:=hsteps (i+1) (by omega)
      rw[Znth_cons [] (i+1) xs rest (by omega),Znth_cons [] (i+1+1) xs rest (by omega),Int.add_sub_cancel,Int.add_sub_cancel] at hh
      exact hh
    · rw[Znth_cons [] moves xs rest hm] at hend
      exact hend

theorem trace_realization (xs:List Int) (hs:BalancedState xs) : BalanceTrace xs (Cost xs) := by
  have aux:∀n:Nat,∀xs:List Int,BalancedState xs→ (Cost xs).toNat=n→ BalanceTrace xs (Cost xs) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro ys hy he
      have hn:=cost_nonneg ys
      by_cases hz:Cost ys=0
      · rw[hz]
        exact uniform_trace_zero ys (sum ys/Zlength ys) (zero_cost_uniform ys hy hz)
      · obtain ⟨zs,hm,hzstate,hcost⟩:=one_step_descent ys hy (by omega)
        have hzn:=cost_nonneg zs
        have hlt:(Cost zs).toNat<n := by omega
        have htrace:=ih (Cost zs).toNat hlt zs hzstate rfl
        have hh:=trace_cons ys zs (Cost zs) hm hzn htrace
        rw[show Cost zs+1=Cost ys by omega] at hh
        exact hh
  exact aux (Cost xs).toNat xs hs rfl

theorem trace_lower_bound (xs:List Int) (hs:BalancedState xs) (moves:Int) (ht:BalanceTrace xs moves) : Cost xs≤moves := by
  have aux:∀n:Nat,∀xs:List Int,BalancedState xs→BalanceTrace xs n→Cost xs≤n := by
    intro n
    induction n with
    | zero =>
      intro ys hy ht
      obtain ⟨target,hu⟩:=trace_zero_uniform ys ht
      rw[uniform_cost_zero ys hy.1 target hu]
      omega
    | succ n ih =>
      intro ys hy ht
      have hpos:0<(n.succ:Int) := by omega
      obtain ⟨zs,hm,hrest⟩:=trace_uncons ys n.succ hpos ht
      rw[show (n.succ:Int)-1=(n:Int) by omega] at hrest
      have hbound:=ih zs (move_preserves ys zs hy hm) hrest
      have hstep:=move_cost_lower ys zs hm
      omega
  have hm:=trace_nonnegative xs moves hs.1 ht
  have hh:=aux moves.toNat xs hs (by rw[Int.toNat_of_nonneg hm];exact ht)
  rw[Int.toNat_of_nonneg hm] at hh
  exact hh

theorem optimal (xs:List Int) (hs:BalancedState xs) : Spec xs (Cost xs) :=
  ⟨trace_realization xs hs,fun moves ht=>trace_lower_bound xs hs moves ht⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P050_440B_balancer_lib
