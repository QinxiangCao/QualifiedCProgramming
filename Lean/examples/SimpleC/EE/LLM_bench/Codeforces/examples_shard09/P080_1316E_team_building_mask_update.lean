import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P080_1316E_team_building_masks
namespace CF09P080
open AUXLib
noncomputable section

theorem nonneg_bits_ext {x y:Int} (hx:0≤x) (hy:0≤y)
    (h:∀j:Int,0≤j → Z.testbit x j=Z.testbit y j) : x=y := by
  cases x with
  | negSucc x => omega
  | ofNat x =>
    cases y with
    | negSucc y => omega
    | ofNat y =>
      apply congrArg Int.ofNat
      apply Nat.eq_of_testBit_eq
      intro j
      exact h j (by omega)

theorem mask_set_bounds {p mask role:Int} (hm:0≤mask ∧ mask<Z.pow 2 p) (hr:0≤role ∧ role<p) :
    0≤Z.lor mask (Z.pow 2 role) ∧ Z.lor mask (Z.pow 2 role)<Z.pow 2 p := by
  cases p with
  | negSucc p => omega
  | ofNat p =>
    cases role with
    | negSucc r => omega
    | ofNat r =>
      cases mask with
      | negSucc m => omega
      | ofNat m =>
        change 0≤Int.ofNat m ∧ Int.ofNat m<(2:Int)^p at hm
        change 0≤Z.lor (Int.ofNat m) ((2:Int)^r) ∧ Z.lor (Int.ofNat m) ((2:Int)^r)<(2:Int)^p
        rw [show (2:Int)^r=Int.ofNat (2^r) from (Int.natCast_pow 2 r).symm,
          show (2:Int)^p=Int.ofNat (2^p) from (Int.natCast_pow 2 p).symm]
        rw [show (2:Int)^p=Int.ofNat (2^p) from (Int.natCast_pow 2 p).symm] at hm
        simp only [Z.lor,Int.ofNat_eq_coe] at hm hr ⊢
        have hmp:m<2^p:=by omega
        have hrp:r<p:=by omega
        have hpow:(2:Nat)^r<2^p:=Nat.pow_lt_pow_right (by decide) hrp
        have h:=Nat.or_lt_two_pow hmp hpow
        change Nat.lor m (2^r)<2^p at h
        omega

theorem mask_xor_bounds {p mask role:Int} (hm:0≤mask ∧ mask<Z.pow 2 p) (hr:0≤role ∧ role<p) :
    0≤Z.lxor mask (Z.pow 2 role) ∧ Z.lxor mask (Z.pow 2 role)<Z.pow 2 p := by
  cases p with
  | negSucc p => omega
  | ofNat p =>
    cases role with
    | negSucc r => omega
    | ofNat r =>
      cases mask with
      | negSucc m => omega
      | ofNat m =>
        change 0≤Int.ofNat m ∧ Int.ofNat m<(2:Int)^p at hm
        change 0≤Z.lxor (Int.ofNat m) ((2:Int)^r) ∧ Z.lxor (Int.ofNat m) ((2:Int)^r)<(2:Int)^p
        rw [show (2:Int)^r=Int.ofNat (2^r) from (Int.natCast_pow 2 r).symm,
          show (2:Int)^p=Int.ofNat (2^p) from (Int.natCast_pow 2 p).symm]
        rw [show (2:Int)^p=Int.ofNat (2^p) from (Int.natCast_pow 2 p).symm] at hm
        simp only [Z.lxor,Int.ofNat_eq_coe] at hm hr ⊢
        have hmp:m<2^p:=by omega
        have hrp:r<p:=by omega
        have hpow:(2:Nat)^r<2^p:=Nat.pow_lt_pow_right (by decide) hrp
        have h:=Nat.xor_lt_two_pow hmp hpow
        change Nat.xor m (2^r)<2^p at h
        omega

theorem mask_add_bit {p mask role:Int} (hm:0≤mask ∧ mask<Z.pow 2 p) (hr:0≤role ∧ role<p) :
    (0≤Z.lor mask (Z.pow 2 role) ∧ Z.lor mask (Z.pow 2 role)<Z.pow 2 p) ∧
    Z.testbit (Z.lor mask (Z.pow 2 role)) role=true ∧
    ∀other:Int,0≤other → other≠role → Z.testbit (Z.lor mask (Z.pow 2 role)) other=Z.testbit mask other := by
  refine ⟨mask_set_bounds hm hr,?_,?_⟩
  · rw [Z.lor_spec,bit_pow_self hr.1,Bool.or_true]
  · intro other ho hne
    rw [Z.lor_spec,bit_pow hr.1 ho,decide_eq_false (Ne.symm hne),Bool.or_false]

theorem mask_remove_bit {p target role:Int} (hm:0≤target ∧ target<Z.pow 2 p) (hr:0≤role ∧ role<p)
    (hb:Z.testbit target role=true) :
    (0≤Z.lxor target (Z.pow 2 role) ∧ Z.lxor target (Z.pow 2 role)<Z.pow 2 p) ∧
    Z.testbit (Z.lxor target (Z.pow 2 role)) role=false ∧
    Z.lor (Z.lxor target (Z.pow 2 role)) (Z.pow 2 role)=target ∧
    ∀other:Int,0≤other → other≠role → Z.testbit (Z.lxor target (Z.pow 2 role)) other=Z.testbit target other := by
  have hx:=mask_xor_bounds hm hr
  refine ⟨hx,?_,?_,?_⟩
  · rw [Z.lxor_spec,bit_pow_self hr.1,hb]
    rfl
  · apply nonneg_bits_ext (mask_set_bounds hx hr).1 hm.1
    intro j hj
    rw [Z.lor_spec,Z.lxor_spec,bit_pow hr.1 hj]
    by_cases he:role=j
    · subst j
      rw [hb,decide_eq_true rfl]
      rfl
    · rw [decide_eq_false he]
      cases Z.testbit target j <;> rfl
  · intro other ho hne
    rw [Z.lxor_spec,bit_pow hr.1 ho,decide_eq_false (Ne.symm hne)]
    cases Z.testbit target other <;> rfl
end
end CF09P080
