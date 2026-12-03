import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_row_correct
import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P093_1750F_majority_count_spec
namespace CF09P093
open AUXLib
noncomputable section

theorem qafter_length (q a:List Int) (i m n:Int) (k:Nat) : Zlength (QAfterNat q a i m n k)=Zlength q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [QAfterNat]
    split_ifs
    · rw [Zlength_replace_Znth,ih]
    · exact ih

theorem qafter_char (q a:List Int) (m i n:Int) (k d:Nat) (hi:0≤i)
    (hk:i+(k:Int)≤2*n+1) (hlen:i+(k:Int)≤Zlength q) (hd:(d:Int)<Zlength q) :
    Znth (d:Int) (QAfterNat q a i m n k) 0=
    if i≤(d:Int) ∧ (d:Int)<i+(k:Int) then
      (Znth (d:Int) q 0+PEntry a q i m ((d:Int)-i))%m else Znth (d:Int) q 0 := by
  induction k generalizing d with
  | zero => rw [if_neg (by omega)]; rfl
  | succ k ih =>
    simp only [QAfterNat]
    rw [if_pos (by omega)]
    have hl:=qafter_length q a i m n k
    by_cases he:(d:Int)=i+(k:Int)
    · rw [he,Znth_replace_Znth_Same 0 _ _ _ (by omega)]
      rw [←he,ih d (by omega) (by omega) hd,if_neg (by omega),if_pos (by omega)]
      have hh:(d:Int)-i=(k:Int):=by omega
      rw [hh]
    · rw [Znth_replace_Znth_Diff 0 _ _ _ _ (by omega) (by omega) (by omega),ih d (by omega) (by omega) hd]
      by_cases h:i≤(d:Int) ∧ (d:Int)<i+(k:Int)
      · rw [if_pos h,if_pos (by omega)]
      · rw [if_neg h,if_neg (by omega)]

theorem znth_zeros (n i:Int) : Znth i (Zeros n) 0=0 := by
  simp only [Zeros,Znth,List.getD,List.getElem?_replicate]
  split_ifs <;> rfl

theorem dp_inv (m n:Int) (hm:0<m) (hn:0≤n) (i:Nat) (hi:(i:Int)≤n) :
    Zlength (DPNat m n i).1=n+2 ∧ Zlength (DPNat m n i).2=2*n+4 ∧
    AOK m (DPNat m n i).1 i ∧ QINV m n (DPNat m n i).2 i := by
  induction i with
  | zero =>
    refine ⟨zeros_length _ (by omega),zeros_length _ (by omega),?_,?_⟩
    · intro k h1 h2
      omega
    · intro d hd
      change Znth (d:Int) (Zeros (2*n+4)) 0=0%m
      rw [znth_zeros]
      exact (Int.zero_emod m).symm
  | succ i ih =>
    obtain ⟨hla,hlq,ha,hqi⟩:=ih (by omega)
    have hq:=qinv_qok m n (DPNat m n i).2 i hn (by omega) hqi
    have ha1:AOK m (DPNat m n i).1 (i+1-1):=by simpa only [Nat.add_sub_cancel] using ha
    have hq1:QOK m (DPNat m n i).2 (i+1-1):=by simpa only [Nat.add_sub_cancel] using hq
    have hcast:(i:Int)+1=((i+1:Nat):Int):=by omega
    simp only [DPNat,hcast,Int.toNat_natCast]
    refine ⟨(Zlength_replace_Znth _ _ _).trans hla,(qafter_length _ _ _ _ _ _).trans hlq,?_,?_⟩
    · intro k hk1 hk2
      by_cases he:k=i+1
      · subst k
        rw [Znth_replace_Znth_Same 0 _ _ _ (by omega)]
        exact arow_correct m _ _ (i+1) (by omega) ha1 hq1
      · rw [Znth_replace_Znth_Diff 0 _ _ _ _ (by omega) (by omega) (by omega)]
        exact ha k hk1 (by omega)
    · intro d hd
      rw [qafter_char _ _ m ((i+1:Nat):Int) n (i+1) d (by omega) (by omega) (by omega) (by omega)]
      by_cases h:((i+1:Nat):Int)≤(d:Int) ∧ (d:Int)<((i+1:Nat):Int)+((i+1:Nat):Int)
      · rw [if_pos h,hqi d hd,ssum_succ]
        have hs:(d:Int)-((i+1:Nat):Int)=((d-(i+1):Nat):Int):=by omega
        rw [hs,pentry_correct m _ _ (i+1) (d-(i+1)) (by omega) ha1 hq1,←Int.add_emod]
        unfold Qg
        rw [if_pos (by omega)]
      · rw [if_neg h,hqi d hd,ssum_succ]
        have hz:Qg d (i+1)=0:=by
          by_cases hdi:d<i+1
          · exact qg_zero_big d (i+1) hdi
          · unfold Qg
            rw [if_neg (by omega)]
        rw [hz,Int.add_zero]

theorem dpa_value (m n:Int) (hm:0<m) (hn:0<n) : Znth n (DPA m n n) 0=count_rated n.toNat%m := by
  obtain ⟨hla,hlq,ha,hq⟩:=dp_inv m n hm (by omega) n.toNat (by omega)
  have hh:=ha n.toNat (by omega) (by omega)
  simpa only [Int.toNat_of_nonneg (show 0≤n by omega),DPA] using hh

theorem dpa_spec (m n:Int) (hm:0<m) (hn:0<n) : Spec n m (Znth n (DPA m n n) 0) := by
  have hh:=spec_of_count n.toNat m (Znth n (DPA m n n) 0) (dpa_value m n hm hn)
  simpa only [Int.toNat_of_nonneg (show 0≤n by omega)] using hh
end
end CF09P093
