import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_vc_steps
namespace CF09P093
open AUXLib
noncomputable section

def WValue (p q:List Int) (i j m:Int) : Int :=
  let l:=(i-j)-Z.quot ((i-j)+j+2) 2
  let w:=if 1≤l then Z.rem (Z.rem 1 m+Znth l p 0-Z.rem 1 m+m) m else Z.rem 1 m
  if 0≤i-j-j-1 then Z.rem (w+Znth (i-j-j-1) q 0) m else w

theorem wfun_bounds (q:List Int) (d j m:Int) (hm:0<m) : 0≤Wfun q d j m ∧ Wfun q d j m<m := by
  unfold Wfun
  dsimp only
  split_ifs <;> exact mod_bounds _ m hm

theorem wvalue_eq (p q:List Int) (i j m n:Int) (hi:1≤i ∧ i≤n) (hj:1≤j ∧ j<i)
    (hm:0<m) (hp:∀k:Int,0≤k ∧ k<n+1 → Znth k p 0=Pow2Mod k m)
    (hq:∀k:Int,0≤Znth k q 0) : WValue p q i j m=Wfun q (i-j) j m := by
  have hquot:Z.quot ((i-j)+j+2) 2=((i-j)+j+2)/2:=quot_nonnegative _ _ (by omega) (by omega)
  have hrem:Z.rem 1 m=1%m:=rem_nonnegative 1 m (by omega)
  let l:=(i-j)-((i-j)+j+2)/2
  have hw:(if 1≤l then Z.rem (Z.rem 1 m+Znth l p 0-Z.rem 1 m+m) m else Z.rem 1 m)=
      (if 1≤l then (1%m+Pow2Mod l m-1%m+m)%m else 1%m) := by
    by_cases hl:1≤l
    · rw [if_pos hl,if_pos hl,hrem,hp l ⟨by omega,by dsimp only [l] at *; omega⟩]
      have hb:=pow2_bounds l m hm
      rw [rem_nonnegative _ m (by omega)]
    · rw [if_neg hl,if_neg hl,hrem]
  unfold WValue Wfun
  dsimp only
  rw [hquot]
  change (if 0≤i-j-j-1 then
      Z.rem ((if 1≤l then Z.rem (Z.rem 1 m+Znth l p 0-Z.rem 1 m+m) m else Z.rem 1 m)+Znth (i-j-j-1) q 0) m
      else (if 1≤l then Z.rem (Z.rem 1 m+Znth l p 0-Z.rem 1 m+m) m else Z.rem 1 m))=_
  rw [hw]
  by_cases hd:0≤i-j-j-1
  · rw [if_pos hd,if_pos hd]
    have hb:0≤(if 1≤l then (1%m+Pow2Mod l m-1%m+m)%m else 1%m):=by
      split_ifs <;> exact (mod_bounds _ m hm).1
    exact rem_nonnegative _ m (by have hh:=hq (i-j-j-1); omega)
  · rw [if_neg hd,if_neg hd]

theorem brow_value (m n i j:Int) (a q:List Int) (ha:a=DPA m n (i-1)) (hq:q=DPQ m n (i-1))
    (hm:0<m) (hn:0≤n) : Z.rem (Znth j a 0*Wfun q (i-j) j m) m=RowBrow m n i j := by
  have hb:=wfun_bounds q (i-j) j m hm
  have ha':0≤Znth j a 0:=by rw [ha]; exact (dpa_nth_bounds m n (i-1) j hm hn).1
  rw [rem_nonnegative _ m (mul_nonneg ha' hb.1),ha,hq]
  rfl
end
end CF09P093
