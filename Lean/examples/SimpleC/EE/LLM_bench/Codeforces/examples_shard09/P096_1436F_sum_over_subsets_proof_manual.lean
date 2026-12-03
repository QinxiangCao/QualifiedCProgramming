import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_proof_manual
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxHeartbeats 700000
set_option maxRecDepth 4000
set_option maxErrors 1000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
private theorem shape_values_rec (storeA : Int  →  Int  →  Int  →  naive_C_Rules.expr)
    (count : Nat) (x lo hi : Int) :
    naive_C_Rules.store_undef_array_rec (fun p i=>naive_C_Rules.exp Int (fun a=>storeA p i a)) x lo hi count
      |-- EX L : List Int, naive_C_Rules.store_array_rec storeA x lo hi L := by
  induction count generalizing lo with
  | zero =>
    intro heap hh
    exact ⟨[],hh.1,rfl,hh.2⟩
  | succ count ih =>
    intro heap hh
    obtain ⟨h1,h2,hj,⟨a,ha⟩,ht⟩:=hh
    obtain ⟨L,hL⟩:=ih (lo+1) h2 ht
    exact ⟨a::L,h1,h2,hj,ha,hL⟩

private theorem shape_values (x n : Int) :
    naive_C_Rules.Int64Array.full_shape x n |-- EX L : List Int,naive_C_Rules.Int64Array.full x n L :=
  shape_values_rec naive_C_Rules.Int64Array.elementStore.storeA n.toNat x 0 n

theorem proof_of_powmod_entail_wit_1_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_1_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_1_1
  left
  intro b e H1 H2 H3 H4 H5
  intro heap hh
  have hb:=rem_bounds b H2
  exact False.elim (by omega)

theorem proof_of_powmod_entail_wit_1_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_1_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_1_2
  left
  intro b e H1 H2 H3 H4 H5
  intro heap hh
  have hb:=rem_bounds b H2
  have hstate:=pow_initial b e ⟨H2,H3⟩
  have rb0:=rem_signed b
  try have rp0:=rem_bounds b (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem b 998244353) := rp0.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : (e <= 100000000000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((0 : Int) <= (Z.rem b 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : ((Z.rem b 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : (1  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : (PowmodState b e (Z.rem b 998244353) e 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

theorem proof_of_powmod_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_2_1
  left
  intro b e e_2 b_2 r H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hb:=rem_bounds (b_2*b_2) (mul_self_nonneg b_2)
  have hr:=rem_bounds (r*b_2) (mul_nonneg H6 H4)
  have he:=shift_bounds e_2 H2
  have hstate:=pow_step b e b_2 e_2 r H4 H6 H2 H8
  rw[if_neg H9] at hstate
  have rb0:=rem_signed (r * b_2)
  try have rp0:=rem_bounds (r * b_2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (r * b_2) 998244353) := rp0.1
  have rb1:=rem_signed (b_2 * b_2)
  try have rp1:=rem_bounds (b_2 * b_2) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (b_2 * b_2) 998244353) := rp1.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (Z.shiftr e_2 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((Z.shiftr e_2 1) <= 100000000000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : ((Z.rem (b_2 * b_2) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : ((0 : Int) <= (Z.rem (r * b_2) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : ((Z.rem (r * b_2) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) (Z.rem (r * b_2) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

theorem proof_of_powmod_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_entail_wit_2_2
  left
  intro b e e_2 b_2 r H1 H2 H3 H4 H5 H6 H7 H8 H9
  intro heap hh
  have hb:=rem_bounds (b_2*b_2) (mul_self_nonneg b_2)
  have hr:=rem_bounds (r*b_2) (mul_nonneg H6 H4)
  have he:=shift_bounds e_2 H2
  have hstate:=pow_step b e b_2 e_2 r H4 H6 H2 H8
  rw[if_pos H9] at hstate
  have rb0:=rem_signed (b_2 * b_2)
  try have rp0:=rem_bounds (b_2 * b_2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (b_2 * b_2) 998244353) := rp0.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= (Z.shiftr e_2 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((Z.shiftr e_2 1) <= 100000000000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((0 : Int) <= (Z.rem (b_2 * b_2) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : ((Z.rem (b_2 * b_2) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : ((0 : Int) <= r) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : (r  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : (PowmodState b e (Z.rem (b_2 * b_2) 998244353) (Z.shiftr e_2 1) r) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

theorem proof_of_powmod_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.powmod_return_wit_1
  left
  intro b e e_2 b_2 r H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  have hfinal:=pow_final b e b_2 e_2 r H8 (by omega) ⟨H6,H7⟩
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (r = (pow_mod (b) (e))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((0 : Int) <= r) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : (r  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_pool_sum_safety_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_4
  left
  intro k S S2 H1 H2 H3 H4 H5 H6 H7
  intro heap hh
  have rb0:=rem_signed ((S * S) - S2)
  try have rp0:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp0.1
  have hp0 : (((Z.rem ((S * S) - S2) 998244353) + 998244353) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((S * S) - S2) 998244353) + 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_15 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_15 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_15
  left
  intro k S S2 retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have rb0:=rem_signed S2
  try have rp0:=rem_bounds S2 (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem S2 998244353) := rp0.1
  have rb1:=rem_signed (k - 1)
  try have rp1:=rem_bounds (k - 1) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (k - 1) 998244353) := rp1.1
  have rb2:=rem_signed ((Z.rem S2 998244353) * retval)
  try have rp2:=rem_bounds ((Z.rem S2 998244353) * retval) (by first | omega | positivity)
  try have rlo2 : 0 ≤ (Z.rem ((Z.rem S2 998244353) * retval) 998244353) := rp2.1
  have hp0 : (((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_19 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_19 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_19
  left
  intro k S S2 retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10
  intro heap hh
  have rb0:=rem_signed S2
  try have rp0:=rem_bounds S2 (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem S2 998244353) := rp0.1
  have hp0 : (((Z.rem S2 998244353) * retval) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem S2 998244353) * retval)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_28 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_28 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_28
  left
  intro k S S2 retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have rb0:=rem_signed (k - 2)
  try have rp0:=rem_bounds (k - 2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (k - 2) 998244353) := rp0.1
  have hp0 : ((retval + (retval_2 * (Z.rem (k - 2) 998244353))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (retval + (retval_2 * (Z.rem (k - 2) 998244353)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_29 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_29 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_29
  left
  intro k S S2 retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have rb0:=rem_signed (k - 2)
  try have rp0:=rem_bounds (k - 2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (k - 2) 998244353) := rp0.1
  have hp0 : ((retval_2 * (Z.rem (k - 2) 998244353)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (retval_2 * (Z.rem (k - 2) 998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_39 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_39 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_39
  left
  intro k S S2 retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have rb0:=rem_signed S2
  try have rp0:=rem_bounds S2 (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem S2 998244353) := rp0.1
  have rb1:=rem_signed (k - 1)
  try have rp1:=rem_bounds (k - 1) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (k - 1) 998244353) := rp1.1
  have rb2:=rem_signed (k - 2)
  try have rp2:=rem_bounds (k - 2) (by first | omega | positivity)
  try have rlo2 : 0 ≤ (Z.rem (k - 2) 998244353) := rp2.1
  have rb3:=rem_signed ((S * S) - S2)
  try have rp3:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo3 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp3.1
  have rb4:=rem_signed ((Z.rem S2 998244353) * retval)
  try have rp4:=rem_bounds ((Z.rem S2 998244353) * retval) (by first | omega | positivity)
  try have rlo4 : 0 ≤ (Z.rem ((Z.rem S2 998244353) * retval) 998244353) := rp4.1
  have rb5:=rem_signed ((Z.rem ((S * S) - S2) 998244353) + 998244353)
  try have rp5:=rem_bounds ((Z.rem ((S * S) - S2) 998244353) + 998244353) (by first | omega | positivity)
  try have rlo5 : 0 ≤ (Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) := rp5.1
  have rb6:=rem_signed (retval + (retval_2 * (Z.rem (k - 2) 998244353)))
  try have rp6:=rem_bounds (retval + (retval_2 * (Z.rem (k - 2) 998244353))) (by first | omega | positivity)
  try have rlo6 : 0 ≤ (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353) := rp6.1
  have rb7:=rem_signed ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))
  try have rp7:=rem_bounds ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) (by first | omega | positivity)
  try have rlo7 : 0 ≤ (Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) := rp7.1
  have hp0 : (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_40 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_40 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_40
  left
  intro k S S2 retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have rb0:=rem_signed (k - 2)
  try have rp0:=rem_bounds (k - 2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (k - 2) 998244353) := rp0.1
  have rb1:=rem_signed ((S * S) - S2)
  try have rp1:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp1.1
  have rb2:=rem_signed ((Z.rem ((S * S) - S2) 998244353) + 998244353)
  try have rp2:=rem_bounds ((Z.rem ((S * S) - S2) 998244353) + 998244353) (by first | omega | positivity)
  try have rlo2 : 0 ≤ (Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) := rp2.1
  have rb3:=rem_signed (retval + (retval_2 * (Z.rem (k - 2) 998244353)))
  try have rp3:=rem_bounds (retval + (retval_2 * (Z.rem (k - 2) 998244353))) (by first | omega | positivity)
  try have rlo3 : 0 ≤ (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353) := rp3.1
  have hp0 : (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_43 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_43 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_43
  left
  intro k S S2 retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have rb0:=rem_signed S2
  try have rp0:=rem_bounds S2 (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem S2 998244353) := rp0.1
  have rb1:=rem_signed (k - 1)
  try have rp1:=rem_bounds (k - 1) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (k - 1) 998244353) := rp1.1
  have rb2:=rem_signed ((S * S) - S2)
  try have rp2:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo2 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp2.1
  have rb3:=rem_signed ((Z.rem S2 998244353) * retval)
  try have rp3:=rem_bounds ((Z.rem S2 998244353) * retval) (by first | omega | positivity)
  try have rlo3 : 0 ≤ (Z.rem ((Z.rem S2 998244353) * retval) 998244353) := rp3.1
  have rb4:=rem_signed ((Z.rem ((S * S) - S2) 998244353) + 998244353)
  try have rp4:=rem_bounds ((Z.rem ((S * S) - S2) 998244353) + 998244353) (by first | omega | positivity)
  try have rlo4 : 0 ≤ (Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) := rp4.1
  have rb5:=rem_signed ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))
  try have rp5:=rem_bounds ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) (by first | omega | positivity)
  try have rlo5 : 0 ≤ (Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) := rp5.1
  have hp0 : (((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_safety_wit_44 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_44 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_safety_wit_44
  left
  intro k S S2 retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have rb0:=rem_signed ((S * S) - S2)
  try have rp0:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp0.1
  have rb1:=rem_signed ((Z.rem ((S * S) - S2) 998244353) + 998244353)
  try have rp1:=rem_bounds ((Z.rem ((S * S) - S2) 998244353) + 998244353) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) := rp1.1
  have hp0 : (((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_pool_sum_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_return_wit_1
  left
  intro k S S2 retval retval_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14
  intro heap hh
  have rb0:=rem_signed S2
  try have rp0:=rem_bounds S2 (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem S2 998244353) := rp0.1
  have rb1:=rem_signed (k - 1)
  try have rp1:=rem_bounds (k - 1) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (k - 1) 998244353) := rp1.1
  have rb2:=rem_signed (k - 2)
  try have rp2:=rem_bounds (k - 2) (by first | omega | positivity)
  try have rlo2 : 0 ≤ (Z.rem (k - 2) 998244353) := rp2.1
  have rb3:=rem_signed ((S * S) - S2)
  try have rp3:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo3 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp3.1
  have rb4:=rem_signed ((Z.rem S2 998244353) * retval)
  try have rp4:=rem_bounds ((Z.rem S2 998244353) * retval) (by first | omega | positivity)
  try have rlo4 : 0 ≤ (Z.rem ((Z.rem S2 998244353) * retval) 998244353) := rp4.1
  have rb5:=rem_signed ((Z.rem ((S * S) - S2) 998244353) + 998244353)
  try have rp5:=rem_bounds ((Z.rem ((S * S) - S2) 998244353) + 998244353) (by first | omega | positivity)
  try have rlo5 : 0 ≤ (Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) := rp5.1
  have rb6:=rem_signed (retval + (retval_2 * (Z.rem (k - 2) 998244353)))
  try have rp6:=rem_bounds (retval + (retval_2 * (Z.rem (k - 2) 998244353))) (by first | omega | positivity)
  try have rlo6 : 0 ≤ (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353) := rp6.1
  have rb7:=rem_signed ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))
  try have rp7:=rem_bounds ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) (by first | omega | positivity)
  try have rlo7 : 0 ≤ (Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) := rp7.1
  have rb8:=rem_signed ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353)))
  try have rp8:=rem_bounds ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) (by first | omega | positivity)
  try have rlo8 : 0 ≤ (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) := rp8.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) = (pool_closed_form (k) (S) (S2))) := by
    have hc:0 ≤ pool_closed_form k S S2 ∧ pool_closed_form k S S2 < 998244353:=by
      unfold pool_closed_form;split
      · omega
      · exact mod_bounds _
    have he:(((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353):Int):F)=((pool_closed_form k S S2:Int):F):=by
      unfold pool_closed_form
      rw[if_neg (by omega)]
      simp only[H1,H5,pow_mod,Int.cast_add,Int.cast_sub,Int.cast_mul,cast_rem,cast_mod]
      have hz:((998244353:Int):F)=0:=by simpa only[Int.emod_self,Int.cast_zero] using (cast_mod 998244353).symm
      rw[hz]
      ring
    have hm:=(cast_mod_eq (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353) (pool_closed_form k S S2)).mp he
    rw[Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt hc.1 hc.2] at hm
    exact hm
  have hp1 : ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * (Z.rem (retval + (retval_2 * (Z.rem (k - 2) 998244353))) 998244353))) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_pool_sum_return_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_return_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_return_wit_2
  left
  intro k S S2 retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11
  intro heap hh
  have rb0:=rem_signed S2
  try have rp0:=rem_bounds S2 (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem S2 998244353) := rp0.1
  have rb1:=rem_signed (k - 1)
  try have rp1:=rem_bounds (k - 1) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (k - 1) 998244353) := rp1.1
  have rb2:=rem_signed ((S * S) - S2)
  try have rp2:=rem_bounds ((S * S) - S2) (by first | omega | positivity)
  try have rlo2 : 0 ≤ (Z.rem ((S * S) - S2) 998244353) := rp2.1
  have rb3:=rem_signed ((Z.rem S2 998244353) * retval)
  try have rp3:=rem_bounds ((Z.rem S2 998244353) * retval) (by first | omega | positivity)
  try have rlo3 : 0 ≤ (Z.rem ((Z.rem S2 998244353) * retval) 998244353) := rp3.1
  have rb4:=rem_signed ((Z.rem ((S * S) - S2) 998244353) + 998244353)
  try have rp4:=rem_bounds ((Z.rem ((S * S) - S2) 998244353) + 998244353) (by first | omega | positivity)
  try have rlo4 : 0 ≤ (Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) := rp4.1
  have rb5:=rem_signed ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353))
  try have rp5:=rem_bounds ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) (by first | omega | positivity)
  try have rlo5 : 0 ≤ (Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) := rp5.1
  have rb6:=rem_signed ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval))
  try have rp6:=rem_bounds ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) (by first | omega | positivity)
  try have rlo6 : 0 ≤ (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) := rp6.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) = (pool_closed_form (k) (S) (S2))) := by
    have hk:k=2:=by omega
    have hc:0 ≤ pool_closed_form k S S2 ∧ pool_closed_form k S S2 < 998244353:=by
      unfold pool_closed_form;split
      · omega
      · exact mod_bounds _
    have he:(((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353):Int):F)=((pool_closed_form k S S2:Int):F):=by
      unfold pool_closed_form
      rw[if_neg (by omega)]
      simp only[H2,hk,pow_mod,Int.cast_add,Int.cast_sub,Int.cast_mul,cast_rem,cast_mod]
      have hz:((998244353:Int):F)=0:=by simpa only[Int.emod_self,Int.cast_zero] using (cast_mod 998244353).symm
      rw[hz]
      norm_num only[Int.reduceSub,Z.pow,Int.cast_zero,Int.cast_one,Int.zero_mul,Int.add_zero,Int.mul_one]
      ring
    have hm:=(cast_mod_eq (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353) (pool_closed_form k S S2)).mp he
    rw[Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt hc.1 hc.2] at hm
    exact hm
  have hp1 : ((0 : Int) <= (Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((Z.rem ((Z.rem ((Z.rem ((Z.rem S2 998244353) * retval) 998244353) * (Z.rem (k - 1) 998244353)) 998244353) + ((Z.rem ((Z.rem ((S * S) - S2) 998244353) + 998244353) 998244353) * retval)) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_pool_sum_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.pool_sum_return_wit_3
  left
  intro k S S2 H1 H2 H3 H4 H5 H6 H7
  intro heap hh
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) = (pool_closed_form (k) (S) (S2))) := by
    simp only[pool_closed_form,if_pos H1]
  have hp1 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((0 : Int)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_solver_safety_wit_17 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_safety_wit_17 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_safety_wit_17
  right
  intro vals freq cnt sum sqsum ans maxv cnts sums squares anslist t d v cur k S S2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hv:= H28 v ⟨by omega,by omega⟩
  have rb0:=rem_signed (Znth v anslist (0 : Int))
  try have rp0:=rem_bounds (Znth v anslist (0 : Int)) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (Znth v anslist (0 : Int)) 998244353) := rp0.1
  have hp0 : (((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) + 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_safety_wit_18 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_safety_wit_18 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_safety_wit_18
  right
  intro vals freq cnt sum sqsum ans maxv cnts sums squares anslist t d v cur k S S2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hv:= H28 v ⟨by omega,by omega⟩
  have rb0:=rem_signed (Znth v anslist (0 : Int))
  try have rp0:=rem_bounds (Znth v anslist (0 : Int)) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (Znth v anslist (0 : Int)) 998244353) := rp0.1
  have hp0 : ((cur - (Z.rem (Znth v anslist (0 : Int)) 998244353)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : ((-9223372036854775808) <= (cur - (Z.rem (Znth v anslist (0 : Int)) 998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_1
  right
  intro vals freq ans maxv cnts sums squares H1 H2 H3 H4 H5 H6 H7 H8
  intro heap hh
  obtain ⟨anslist,harr⟩:=shape_values ans (maxv+1) heap hh
  have hlen:=naive_C_Rules.Int64Array.full_Zlength ans (maxv+1) anslist heap harr
  have hb:=table_bounds vals freq cnts sums squares maxv H8 H4 H6
  have hlo:=maximum_lower vals
  have hhi:=maximum_upper vals (by
    intro x hx;obtain ⟨i,hi,he⟩:=mem_index vals x hx;rw[←he];exact (H5 i hi).2)
  have ha:AnsExactPrefix vals freq maxv anslist maxv:=by intro w hw;omega
  have hsp:
    (naive_C_Rules.Int64Array.full ans (maxv+1) anslist)
    |-- (naive_C_Rules.Int64Array.full ans (maxv + 1) (anslist)) := by
    exact fun _ h=>h
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (Pre vals freq) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : (1 <= ((@Zlength Int) (vals))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : (((@Zlength Int) (vals)) <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : (((@Zlength Int) (freq)) = ((@Zlength Int) (vals))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength Int) (vals)))) -> ((1 <= (Znth i vals (0 : Int))) ∧ ((Znth i vals (0 : Int)) <= 100000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : forall (i : Int), ((((0 : Int) <= i) ∧ (i  <  ((@Zlength Int) (freq)))) -> ((1 <= (Znth i freq (0 : Int))) ∧ ((Znth i freq (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : (maxv = (maximum_value (vals))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp7 : (1 <= maxv) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp8 : (maxv <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp9 : ((0 : Int) <= maxv) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp10 : (maxv <= maxv) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp11 : (aggregate_arrays vals freq cnts sums squares maxv) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp12 : (((@Zlength Int) ((anslist))) = (maxv + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp13 : forall (w : Int), ((((0 : Int) <= w) ∧ (w <= maxv)) -> (((((((0 : Int) <= (Znth w cnts (0 : Int))) ∧ ((Znth w cnts (0 : Int)) <= 1000000000)) ∧ ((0 : Int) <= (Znth w sums (0 : Int)))) ∧ ((Znth w sums (0 : Int))  <  998244353)) ∧ ((0 : Int) <= (Znth w squares (0 : Int)))) ∧ ((Znth w squares (0 : Int))  <  998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp14 : forall (w : Int), (((maxv  <  w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w (anslist) (0 : Int))) ∧ ((Znth w (anslist) (0 : Int))  <  998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp15 : (AnsExactPrefix vals freq maxv (anslist) maxv) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨anslist,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap harr⟩

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_2
  right
  intro vals freq maxv cnts sums squares anslist d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hp:=aggregate_initial cnts sums squares d
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= d) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : (1 <= ((1:Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : (d = (((1:Int)) * d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : (d <= d) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : (d <= ((maximum_value (vals)) + d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : (((((1:Int)) - 1) * d) <= (maximum_value (vals))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : ((((1:Int)) - 1) <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp8 : ((0 : Int) <= ((((1:Int)) - 1) * 1000000000)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp9 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp10 : ((0 : Int)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp11 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp12 : ((0 : Int)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp13 : (PoolAggregate cnts sums squares d (((1:Int)) - 1) (0 : Int) (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨(1:Int),hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hsp heap hh⟩

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_3
  right
  intro vals freq maxv cnts sums squares anslist t d v k S S2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hv:=H27 (t*d) ⟨by nlinarith only[H11,H13],by omega⟩
  have hp:=aggregate_step cnts sums squares d t k S S2 (by omega) H29 (by omega) (by omega)
  have ht:t  ≤  100000:=by nlinarith only[H1,H10,H11,H13,H14]
  have rb0:=rem_signed (S + (Znth (t * d) sums (0 : Int)))
  try have rp0:=rem_bounds (S + (Znth (t * d) sums (0 : Int))) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353) := rp0.1
  have rb1:=rem_signed (S2 + (Znth (t * d) squares (0 : Int)))
  try have rp1:=rem_bounds (S2 + (Znth (t * d) squares (0 : Int))) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353) := rp1.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= (t+1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : (((t * d) + d) = ((t+1) * d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : (d <= ((t * d) + d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : (((t * d) + d) <= ((maximum_value (vals)) + d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : ((((t+1) - 1) * d) <= (maximum_value (vals))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : (((t+1) - 1) <= 100000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : ((0 : Int) <= (k + (Znth (t * d) cnts (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp7 : ((k + (Znth (t * d) cnts (0 : Int))) <= (((t+1) - 1) * 1000000000)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp8 : ((0 : Int) <= (Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp9 : ((Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp10 : ((0 : Int) <= (Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp11 : ((Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp12 : (PoolAggregate cnts sums squares d ((t+1) - 1) (k + (Znth (t * d) cnts (0 : Int))) (Z.rem (S + (Znth (t * d) sums (0 : Int))) 998244353) (Z.rem (S2 + (Znth (t * d) squares (0 : Int))) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨t+1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hsp heap hh⟩

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_4
  right
  intro vals freq maxv cnts sums squares anslist t d v k S S2 retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30 H31 H32 H33
  intro heap hh
  have hv:=values_bounds vals H9
  have hf:∀ n ∈ freq,0 ≤ n:=by
    intro n hn;obtain ⟨i,hi,he⟩:=mem_index freq n hn;have hb:=H10 i hi;omega
  have hp:=pool_closed vals freq cnts sums squares d (t-1) maxv k S S2 H5 H8 H28 H14 (by omega) H20
    (by nlinarith only[H4,H17]) (by intro i hi;have hb:=hv _ (SumLib.Znth_In_Zlength vals 0 i hi);omega) hf H32
  have hs:=peel_initial vals freq d retval (H1.trans hp)
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (PeelState vals freq d 1 retval) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hsp heap hh⟩

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_5
  intro vals freq cnt sum sqsum ans maxv cnts sums squares anslist d cur k S S2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  Exists cnts sums squares anslist (2 : Int)
  split_pure_spatial
  · cancel
  · split_pures <;> dump_pre_spatial
    all_goals first | assumption | omega

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_6
  right
  intro vals freq maxv cnts sums squares anslist t d v cur k S S2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hv:=H28 (t*d) ⟨by nlinarith only[H11,H13],by omega⟩
  have hp:=peel_step vals freq anslist d t maxv cur H11 H13 (by omega) H29 H30 ⟨H17,H18⟩ hv
  have rb0:=rem_signed (Znth (t * d) anslist (0 : Int))
  try have rp0:=rem_bounds (Znth (t * d) anslist (0 : Int)) (by first | omega | positivity)
  try have rlo0 : 0 ≤ (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353) := rp0.1
  have rb1:=rem_signed ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353)
  try have rp1:=rem_bounds ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) (by first | omega | positivity)
  try have rlo1 : 0 ≤ (Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353) := rp1.1
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (2 <= (t+1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : (((t * d) + d) = ((t+1) * d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : ((2 * d) <= ((t * d) + d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp3 : (((t * d) + d) <= ((maximum_value (vals)) + d)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp4 : ((0 : Int) <= (Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp5 : ((Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353)  <  998244353) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp6 : (PeelState vals freq d ((t+1) - 1) (Z.rem ((cur - (Z.rem (Znth (t * d) anslist (0 : Int)) 998244353)) + 998244353) 998244353)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨t+1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

theorem proof_of_solver_entail_wit_7 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_7 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_entail_wit_7
  right
  intro vals freq maxv cnts sums squares anslist t d v cur k S S2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25 H26 H27 H28 H29 H30
  intro heap hh
  have hv:=values_bounds vals H6
  have hc:=peel_finish vals freq d t maxv cur H11 H13 (by nlinarith only[H14,H16]) (by omega)
    (by intro x hx;have hb:=hv x hx;omega) H29
  have ha:=answer_step vals freq anslist d maxv cur H26 ⟨by omega,by omega⟩ H30 hc
  have hb:∀w,d-1 < w ∧ w ≤ maxv → 0 ≤ Znth w (replace_Znth d cur anslist) 0 ∧ Znth w (replace_Znth d cur anslist) 0 < 998244353:=by
    intro w hw;by_cases he:w=d
    · subst w;rw[Znth_replace_Znth_Same 0 anslist d cur ⟨by omega,by omega⟩];exact ⟨H17,H18⟩
    · rw[Znth_replace_Znth_Diff 0 anslist d w cur ⟨by omega,by omega⟩ ⟨by omega,by omega⟩ (Ne.symm he)]
      exact H28 w ⟨by omega,hw.2⟩
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (AnsExactPrefix vals freq maxv ((@replace_Znth Int) (d) (cur) (anslist)) (d - 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp1 : forall (w : Int), ((((d - 1)  <  w) ∧ (w <= maxv)) -> (((0 : Int) <= (Znth w ((@replace_Znth Int) (d) (cur) (anslist)) (0 : Int))) ∧ ((Znth w ((@replace_Znth Int) (d) (cur) (anslist)) (0 : Int))  <  998244353))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  have hp2 : (((@Zlength Int) (((@replace_Znth Int) (d) (cur) (anslist)))) = (maxv + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_goal.solver_return_wit_1
  right
  intro vals freq ans maxv cnts sums squares anslist d H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hf:∀ n ∈ freq,0 ≤ n:=by
    intro n hn;obtain ⟨i,hi,he⟩:=mem_index freq n hn;have hb:=H7 i hi;omega
  have hfinal:=solver_spec vals freq (Znth 1 anslist 0) H2 (by simp only[Zlength,Int.ofNat_eq_coe] at H5;omega) hf (H17 1 ⟨by omega,H9⟩)
  have hsp:
    (naive_C_Rules.Int64Array.full ans (maxv + 1) anslist)
    |-- (naive_C_Rules.Int64Array.full_shape ans (maxv + 1)) := by
    exact naive_C_Rules.Int64Array.full_to_full_shape ans (maxv+1) anslist
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_lib.Spec  vals freq (Znth 1 anslist (0 : Int))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_replace_Znth,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega) | nlinarith
  exact ⟨hp0,hsp heap hh⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P096_1436F_sum_over_subsets_proof_manual
