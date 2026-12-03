import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_tail_count
namespace CF09P093
open AUXLib

theorem lmax_facts (d j:Nat) : 2*Lmax_of d j≤D_of d j ∧ D_of d j≤2*Lmax_of d j+1 := by
  unfold Lmax_of D_of
  omega

theorem sum_split_B (d j:Nat) (hj:1≤j) (hd:0≤D_of d j) :
    Ssum (fun l => cntG l (-(j:Int)+((d-l:Nat):Int))) d=
    cntQ (D_of d j).toNat+((2:Int)^(Lmax_of d j).toNat-1) := by
  obtain ⟨hl1,hl2⟩:=lmax_facts d j
  have hddef:D_of d j=(d:Int)-(j:Int)-1:=rfl
  have hlpos:0≤Lmax_of d j:=by omega
  let dn:=(D_of d j).toNat
  let m:=(Lmax_of d j).toNat
  have hdn:(dn:Int)=D_of d j:=by dsimp only [dn]; omega
  have hm:(m:Int)=Lmax_of d j:=by dsimp only [m]; omega
  have hdnd:dn≤d:=by omega
  have hm1:2*m≤dn:=by omega
  have hm2:dn≤2*m+1:=by omega
  rw [ssum_trunc _ dn d hdnd (by
    intro l hl
    apply cntG_zero
    omega)]
  have he:Ssum (fun l => cntG l (-(j:Int)+((d-l:Nat):Int))) dn=
      Ssum (fun l => (if dn-l<l then cntP l (dn-l) else 0)+
        (if dn-l<l then 0 else (2:Int)^(l-1))) dn:=by
    apply ssum_ext
    intro l hl hld
    rw [cntG_cntP l _ (by omega)]
    have hindex:(-(j:Int)+((d-l:Nat):Int)-1).toNat=dn-l:=by omega
    rw [hindex]
    by_cases hc:dn-l<l
    · rw [if_pos hc,if_pos hc,Int.add_zero]
    · rw [if_neg hc,if_neg hc,Int.zero_add,cntP_full l (dn-l) hl (by omega)]
  rw [he,ssum_plus]
  change cntQ dn+Ssum (fun l => if dn-l<l then 0 else (2:Int)^(l-1)) dn=
    cntQ dn+((2:Int)^m-1)
  congr 1
  rw [ssum_trunc _ m dn (by omega) (by
    intro l hl
    exact if_pos (by omega))]
  have he':Ssum (fun l => if dn-l<l then 0 else (2:Int)^(l-1)) m=
      Ssum (fun l => (2:Int)^(l-1)) m:=by
    apply ssum_ext
    intro l hl hlm
    exact if_neg (by omega)
  rw [he',ssum_pow]

theorem w_formula (d j:Nat) (hj:1≤j) : cntW d j=Wformula d j := by
  rw [cntW_cnt d j hj,cnt_gcb]
  unfold Wformula
  obtain ⟨hl1,hl2⟩:=lmax_facts d j
  have hddef:D_of d j=(d:Int)-(j:Int)-1:=rfl
  by_cases hd:0≤D_of d j
  · rw [if_pos hd,sum_split_B d j hj hd]
    by_cases hl:1≤Lmax_of d j
    · rw [if_pos hl]; omega
    · rw [if_neg hl]
      have hz:Lmax_of d j=0:=by omega
      rw [hz]
      simp only [Int.toNat_zero,pow_zero,sub_self,Int.add_zero,Int.zero_add]
  · rw [if_neg hd,if_neg (show ¬1≤Lmax_of d j by omega)]
    have he:Ssum (fun l => cntG l (-(j:Int)+((d-l:Nat):Int))) d=0:=by
      calc
        _ = Ssum (fun _ => 0) d := by
          apply ssum_ext
          intro l hl hld
          apply cntG_zero
          omega
        _ = 0 := ssum_zero d
    rw [he]
    omega
end CF09P093
