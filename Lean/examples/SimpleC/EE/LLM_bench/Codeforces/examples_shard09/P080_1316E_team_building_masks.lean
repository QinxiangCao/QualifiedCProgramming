import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_popcount
namespace CF09P080
open AUXLib SumLib
noncomputable section

theorem pow_nat (p:Int) (hp:0≤p) : Z.pow 2 p=(2:Int)^p.toNat := by
  cases p <;> first | rfl | omega

theorem pow_positive (p:Int) (hp:0≤p) : 0<Z.pow 2 p := by
  rw [pow_nat p hp]
  positivity

theorem bit_high_false {p mask role:Int} (hp:0≤p) (hm:0≤mask ∧ mask<Z.pow 2 p) (hr:p≤role) :
    Z.testbit mask role=false := by
  cases mask with
  | negSucc m => omega
  | ofNat m =>
    cases role with
    | negSucc r => omega
    | ofNat r =>
      change Nat.testBit m r=false
      apply Nat.testBit_lt_two_pow
      rw [pow_nat p hp,show (2:Int)^p.toNat=Int.ofNat (2^p.toNat) from (Int.natCast_pow 2 p.toNat).symm] at hm
      have hmp:m<2^p.toNat:=by simp only [Int.ofNat_eq_coe] at hm; omega
      have hpr:2^p.toNat≤(2:Nat)^r:=Nat.pow_le_pow_right (by decide) (by simp only [Int.ofNat_eq_coe] at hr; omega)
      omega

theorem mask_zero {p mask:Int} (hp:0≤p) (hm:0≤mask ∧ mask<Z.pow 2 p)
    (hb:∀role:Int,0≤role ∧ role<p → Z.testbit mask role=false) : mask=0 := by
  cases mask with
  | negSucc m => omega
  | ofNat m =>
    have he:m=0:=by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.zero_testBit]
      by_cases hi:(i:Int)<p
      · exact hb i ⟨by omega,hi⟩
      · exact bit_high_false hp hm (show p≤(i:Int) by omega)
    rw [he]
    rfl

theorem bit_pow_self {role:Int} (hr:0≤role) : Z.testbit (Z.pow 2 role) role=true := by
  cases role with
  | negSucc r => omega
  | ofNat r =>
    change Z.testbit ((2:Int)^r) (r:Int)=true
    rw [show (2:Int)^r=Int.ofNat (2^r) from (Int.natCast_pow 2 r).symm]
    exact Nat.testBit_two_pow_self

theorem bit_pow {role bit:Int} (hr:0≤role) (hb:0≤bit) :
    Z.testbit (Z.pow 2 role) bit=decide (role=bit) := by
  cases role with
  | negSucc r => omega
  | ofNat r =>
    cases bit with
    | negSucc b => omega
    | ofNat b =>
      change Z.testbit ((2:Int)^r) (b:Int)=decide (Int.ofNat r=Int.ofNat b)
      rw [show (2:Int)^r=Int.ofNat (2^r) from (Int.natCast_pow 2 r).symm]
      have he:(Int.ofNat r=Int.ofNat b)↔r=b:=by simp only [Int.ofNat_eq_coe]; omega
      simp only [Z.testbit,Nat.testBit_two_pow,he]
end
end CF09P080
