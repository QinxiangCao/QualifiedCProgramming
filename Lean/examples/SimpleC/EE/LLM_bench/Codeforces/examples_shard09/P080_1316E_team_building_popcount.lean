import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_bits
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem shift_testbit (v k j:Int) (hv:0≤v) (hk:0≤k) (hj:0≤j) :
    Z.testbit (Z.shiftr v k) j=Z.testbit v (k+j) := by
  rw [shift_right v k hk]
  cases v with
  | negSucc v => omega
  | ofNat v =>
    cases k with
    | negSucc k => omega
    | ofNat k =>
      cases j with
      | negSucc j => omega
      | ofNat j =>
        change Nat.testBit (v>>>k) j=Nat.testBit v (k+j)
        exact Nat.testBit_shiftRight v

theorem testbit_zero (j:Int) : Z.testbit 0 j=false := by
  cases j <;> simp only [Z.testbit,Nat.zero_testBit]

theorem bitsum_zero {v:Int} (bits:List Int) (h:∀b∈bits,Z.testbit v b=false) : BitSum v bits=0 := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    have hb:=h b (List.mem_cons_self)
    have hs:=ih (fun x hx => h x (List.mem_cons_of_mem b hx))
    change (if Z.testbit v b then 1 else 0)+BitSum v bs=0
    rw [hb,hs]
    rfl

theorem popcount_finish {v r c:Int} (hv:0≤v ∧ v<128) (hr:r=0) (hs:BitCountProgress v r c) : BitCount v c := by
  rcases hs with ⟨k,hk,hrk,hc⟩
  have hz:Z.shiftr v k=0:=by omega
  have hb:BitSum v (Zrange k 32)=0:=by
    apply bitsum_zero
    intro j hj
    have hjb:=(In_Zrange k 32 j).mpr hj
    have ht:=shift_testbit v k (j-k) hv.1 hk.1 (by omega)
    rw [hz,testbit_zero,show k+(j-k)=j by omega] at ht
    exact ht.symm
  change c=BitSum v (Zrange 0 32)
  rw [range_split hk,bitsum_append,hb,add_zero]
  exact hc
end
end CF09P080
