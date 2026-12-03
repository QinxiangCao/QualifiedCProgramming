import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_wformula
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_partition
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_bounds
namespace CF09P093
open AUXLib
noncomputable section

def AOK (m:Int) (a:List Int) (i:Nat) : Prop := ∀k:Nat,1≤k → k≤i → Znth (k:Int) a 0=count_rated k%m
def QOK (m:Int) (q:List Int) (i:Nat) : Prop := ∀d:Nat,d≤i → Znth (d:Int) q 0=cntQ d%m
def Qg (d l:Nat) : Int := if d-l<l then cntP l (d-l) else 0
def QINV (m n:Int) (q:List Int) (i:Nat) : Prop := ∀d:Nat,(d:Int)≤2*n → Znth (d:Int) q 0=Ssum (Qg d) i%m

theorem cntP_zero (l:Nat) : cntP l 0=0 := by rw [←stop_cumul]; rfl
theorem qg_zero_big (d l:Nat) (h:d<l) : Qg d l=0 := by
  unfold Qg
  rw [Nat.sub_eq_zero_of_le (by omega),if_pos (by omega),cntP_zero]
theorem ssum_qg_stab (d i:Nat) (h:d≤i) : Ssum (Qg d) i=cntQ d :=
  ssum_trunc (Qg d) d i h (qg_zero_big d)
theorem qinv_qok (m n:Int) (q:List Int) (i:Nat) (hn:0≤n) (hi:(i:Int)≤n)
    (h:QINV m n q i) : QOK m q i := by
  intro d hd
  rw [h d (by omega),ssum_qg_stab d i hd]

theorem wfun_w1 (m l:Int) :
    (if 1≤l then (1%m+Pow2Mod l m-1%m+m)%m else 1%m)=
    (1+(if 1≤l then (2:Int)^l.toNat-1 else 0))%m := by
  by_cases hl:1≤l
  · simp only [if_pos hl,Pow2Mod,if_neg (show ¬l<0 by omega)]
    have he:1%m+(2:Int)^l.toNat%m-1%m+m=(2:Int)^l.toNat%m+m:=by omega
    rw [he,Int.add_emod_right,Int.emod_emod]
    congr 1
    omega
  · rw [if_neg hl,if_neg hl,Int.add_zero]

theorem wfun_correct (m:Int) (q:List Int) (i j:Nat) (hj:1≤j) (hji:j<i)
    (hq:QOK m q (i-1)) : Wfun q ((i:Int)-(j:Int)) (j:Int) m=Wformula (i-j) j%m := by
  have hsub:(i:Int)-(j:Int)=((i-j:Nat):Int):=by omega
  rw [hsub]
  unfold Wfun Wformula
  dsimp only
  rw [wfun_w1]
  change (if 0≤D_of (i-j) j then
      ((1+(if 1≤Lmax_of (i-j) j then (2:Int)^(Lmax_of (i-j) j).toNat-1 else 0))%m+
        Znth (D_of (i-j) j) q 0)%m else
      (1+(if 1≤Lmax_of (i-j) j then (2:Int)^(Lmax_of (i-j) j).toNat-1 else 0))%m)=_
  have hd:D_of (i-j) j=(i:Int)-2*(j:Int)-1:=by unfold D_of; omega
  by_cases h:0≤D_of (i-j) j
  · rw [if_pos h,if_pos h]
    have hnat:D_of (i-j) j=((D_of (i-j) j).toNat:Int):=by omega
    rw [hnat,hq _ (by omega),Int.emod_add_emod,Int.add_emod_emod,Int.toNat_natCast]
  · rw [if_neg h,if_neg h,Int.add_zero]

theorem brow_correct (m:Int) (a q:List Int) (i j:Nat) (hj:1≤j) (hji:j<i)
    (ha:AOK m a (i-1)) (hq:QOK m q (i-1)) : BrowEntry a q (i:Int) (j:Int) m=count_stop i j%m := by
  unfold BrowEntry
  rw [ha j hj (by omega),wfun_correct m q i j hj hji hq,←Int.mul_emod,
    ←w_formula (i-j) j hj,fiber_count i j hj hji]

theorem blocked_nat_correct (m:Int) (a q:List Int) (i c:Nat) (hc:c≤i-1)
    (ha:AOK m a (i-1)) (hq:QOK m q (i-1)) :
    BlockedNat a q (i:Int) m c=Ssum (fun j => count_stop i j) c%m := by
  induction c with
  | zero => change 0=0%m; exact (Int.zero_emod m).symm
  | succ c ih =>
    simp only [BlockedNat]
    rw [ih (by omega),show (c:Int)+1=((c+1:Nat):Int) by omega,brow_correct m a q i (c+1) (by omega) (by omega) ha hq,←Int.add_emod,←ssum_succ]

theorem arow_correct (m:Int) (a q:List Int) (i:Nat) (hi:1≤i)
    (ha:AOK m a (i-1)) (hq:QOK m q (i-1)) : ARowVal a q (i:Int) m=count_rated i%m := by
  unfold ARowVal Blocked Pow2Mod
  have hnat:((i:Int)-1).toNat=i-1:=by omega
  rw [if_neg (by omega),hnat,blocked_nat_correct m a q i (i-1) (by omega) ha hq,
    Int.add_emod_right,Int.emod_emod,Int.emod_sub_emod,Int.sub_emod_emod]
  have hp:=partition_pow i hi
  congr 1
  omega

theorem run_nat_correct (m:Int) (a q:List Int) (i k:Nat) (hk:k≤i)
    (ha:AOK m a (i-1)) (hq:QOK m q (i-1)) :
    RunNat a q (i:Int) m k=Ssum (fun j => count_stop i j) (k-1)%m := by
  induction k with
  | zero => change 0=0%m; exact (Int.zero_emod m).symm
  | succ k ih =>
    rw [RunNat,ih (by omega)]
    cases k with
    | zero => simp only [RowC,Nat.zero_sub,Nat.zero_add,Nat.sub_self,Nat.cast_zero,ite_true,Ssum,List.range'_zero,List.map_nil,List.foldr_nil,Int.zero_emod,Int.add_zero]
    | succ k =>
      rw [RowC,if_neg (by omega),if_pos (by omega),brow_correct m a q i (k+1) (by omega) (by omega) ha hq,
        ←Int.add_emod,Nat.add_sub_cancel,Nat.add_sub_cancel,←ssum_succ]

theorem pentry_correct (m:Int) (a q:List Int) (i t:Nat) (ht:t<i)
    (ha:AOK m a (i-1)) (hq:QOK m q (i-1)) : PEntry a q (i:Int) m (t:Int)=cntP i t%m := by
  unfold PEntry RunUpto
  rw [show ((t:Int)+1).toNat=t+1 by omega,run_nat_correct m a q i (t+1) (by omega) ha hq,
    Nat.add_sub_cancel,stop_cumul]
end
end CF09P093
