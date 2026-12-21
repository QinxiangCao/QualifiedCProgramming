import SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal
set_option maxHeartbeats 2000000
namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
local instance : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩



set_option maxRecDepth 4000
set_option linter.unusedVariables false



set_option maxHeartbeats 500000
set_option maxRecDepth 4000
set_option maxErrors 1000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

theorem proof_of_power_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_entail_wit_1
  left
  intro b e H1 H2 H3 H4
  intro heap hh
  have hb:=rem_bounds b H1
  have hs:PowerLoopState b e 1 (Z.rem b 1000000007) e:=by
    rw[rem_eq_mod b H1];exact power_initial b e H3
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= b) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (b  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (e <= 1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : ((0 : Int) <= (Z.rem b 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : ((Z.rem b 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (1  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : ((0 : Int) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (e <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (PowerLoopState b e 1 (Z.rem b 1000000007) e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

theorem proof_of_power_entail_wit_2_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_entail_wit_2_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_entail_wit_2_1
  left
  intro b e b_2 r e_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hshift:=shift_bounds e_2 H9
  have hs:=H11
  rw[shift_odd e_2 H13] at hs
  have hb:=rem_bounds (b_2*b_2) (mul_nonneg H5 H5)
  have hr:=rem_bounds (r*b_2) (mul_nonneg H7 H5)
  have hstep:=power_odd_step b e r b_2 (Z.shiftr e_2 1) hshift.1 hs
  have hbe:=rem_eq_mod (b_2*b_2) (mul_nonneg H5 H5)
  have hre:=rem_eq_mod (r*b_2) (mul_nonneg H7 H5)
  change PowerLoopState b e ((r*b_2)%1000000007) ((b_2*b_2)%1000000007) (Z.shiftr e_2 1) at hstep
  rw[←hbe,←hre] at hstep
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= b) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (b  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (e <= 1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : ((Z.rem (b_2 * b_2) 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ((0 : Int) <= (Z.rem (r * b_2) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : ((Z.rem (r * b_2) 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : ((0 : Int) <= (Z.shiftr e_2 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((Z.shiftr e_2 1) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (PowerLoopState b e (Z.rem (r * b_2) 1000000007) (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

theorem proof_of_power_entail_wit_2_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_entail_wit_2_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_entail_wit_2_2
  left
  intro b e b_2 r e_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hshift:=shift_bounds e_2 H9
  have hs:=H11
  rw[shift_even e_2 H13] at hs
  have hb:=rem_bounds (b_2*b_2) (mul_nonneg H5 H5)
  have hr:=rem_bounds (r*b_2) (mul_nonneg H7 H5)
  have hstep:=power_even_step b e r b_2 (Z.shiftr e_2 1) hshift.1 hs
  have hbe:=rem_eq_mod (b_2*b_2) (mul_nonneg H5 H5)
  have hre:=rem_eq_mod (r*b_2) (mul_nonneg H7 H5)
  change PowerLoopState b e r ((b_2*b_2)%1000000007) (Z.shiftr e_2 1) at hstep
  rw[←hbe] at hstep
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= b) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (b  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((0 : Int) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (e <= 1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : ((0 : Int) <= (Z.rem (b_2 * b_2) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : ((Z.rem (b_2 * b_2) 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ((0 : Int) <= r) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (r  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : ((0 : Int) <= (Z.shiftr e_2 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((Z.shiftr e_2 1) <= e) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (PowerLoopState b e r (Z.rem (b_2 * b_2) 1000000007) (Z.shiftr e_2 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hsp heap hh⟩

theorem proof_of_power_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.power_return_wit_1
  left
  intro b e b_2 r e_2 H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
  intro heap hh
  have hs:=H11
  rw[H12] at hs
  have hfinal:=power_final b e r b_2 ⟨H7,H8⟩ hs
  have hsp:
    TT && emp
    |-- emp := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ((0 : Int) <= r) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (r  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (ModPower b e r) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1,hp2,hsp heap hh⟩

theorem proof_of_solver_safety_wit_16 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_16 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_16
  left
  intro values a n l1 i j fact total retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hval:=H11 i ⟨H14,H15⟩
  have hcnt:=rem_bounds (j-i) (by omega)
  have hv:=rem_bounds (Znth i l1 0) (by omega)
  have hf:=rem_bounds fact H19
  have hprod1:=product_bounds (Z.rem fact 1000000007) retval hf ⟨H1,H2⟩
  have hprod2:=product_bounds (Z.rem (j-i) 1000000007) (Z.rem (Znth i l1 0) 1000000007) hcnt hv
  have hshare:=rem_bounds (Z.rem fact 1000000007*retval) hprod1.1
  have hchunk:=rem_bounds (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) hprod2.1
  have hprod3:=product_bounds _ _ hchunk hshare
  have htotal:=rem_bounds (total+Z.rem (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) 1000000007*Z.rem (Z.rem fact 1000000007*retval) 1000000007) (by omega)
  have hp0 : (((Z.rem fact 1000000007) * retval) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : ((-9223372036854775808) <= ((Z.rem fact 1000000007) * retval)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_safety_wit_27 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_27 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_27
  left
  intro values a n l1 i j fact total retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hval:=H11 i ⟨H14,H15⟩
  have hcnt:=rem_bounds (j-i) (by omega)
  have hv:=rem_bounds (Znth i l1 0) (by omega)
  have hf:=rem_bounds fact H19
  have hprod1:=product_bounds (Z.rem fact 1000000007) retval hf ⟨H1,H2⟩
  have hprod2:=product_bounds (Z.rem (j-i) 1000000007) (Z.rem (Znth i l1 0) 1000000007) hcnt hv
  have hshare:=rem_bounds (Z.rem fact 1000000007*retval) hprod1.1
  have hchunk:=rem_bounds (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) hprod2.1
  have hprod3:=product_bounds _ _ hchunk hshare
  have htotal:=rem_bounds (total+Z.rem (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) 1000000007*Z.rem (Z.rem fact 1000000007*retval) 1000000007) (by omega)
  have hp0 : ((total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : ((-9223372036854775808) <= (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_safety_wit_28 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_28 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_28
  left
  intro values a n l1 i j fact total retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hval:=H11 i ⟨H14,H15⟩
  have hcnt:=rem_bounds (j-i) (by omega)
  have hv:=rem_bounds (Znth i l1 0) (by omega)
  have hf:=rem_bounds fact H19
  have hprod1:=product_bounds (Z.rem fact 1000000007) retval hf ⟨H1,H2⟩
  have hprod2:=product_bounds (Z.rem (j-i) 1000000007) (Z.rem (Znth i l1 0) 1000000007) hcnt hv
  have hshare:=rem_bounds (Z.rem fact 1000000007*retval) hprod1.1
  have hchunk:=rem_bounds (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) hprod2.1
  have hprod3:=product_bounds _ _ hchunk hshare
  have htotal:=rem_bounds (total+Z.rem (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) 1000000007*Z.rem (Z.rem fact 1000000007*retval) 1000000007) (by omega)
  have hp0 : (((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : ((-9223372036854775808) <= ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_safety_wit_30 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_30 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_safety_wit_30
  left
  intro values a n l1 i j fact total retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hval:=H11 i ⟨H14,H15⟩
  have hcnt:=rem_bounds (j-i) (by omega)
  have hv:=rem_bounds (Znth i l1 0) (by omega)
  have hf:=rem_bounds fact H19
  have hprod1:=product_bounds (Z.rem fact 1000000007) retval hf ⟨H1,H2⟩
  have hprod2:=product_bounds (Z.rem (j-i) 1000000007) (Z.rem (Znth i l1 0) 1000000007) hcnt hv
  have hshare:=rem_bounds (Z.rem fact 1000000007*retval) hprod1.1
  have hchunk:=rem_bounds (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) hprod2.1
  have hprod3:=product_bounds _ _ hchunk hshare
  have htotal:=rem_bounds (total+Z.rem (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) 1000000007*Z.rem (Z.rem fact 1000000007*retval) 1000000007) (by omega)
  have hp0 : (((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) <= 9223372036854775807) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : ((-9223372036854775808) <= ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp0,hp1⟩

theorem proof_of_solver_entail_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_1
  left
  intro values a n l1 H1 H2 H3 H4 H5 H6
  intro heap hh
  have hl:Zlength l1=n:=by have hh:=congrArg Int.ofNat H1.length_eq;change Zlength values=Zlength l1 at hh;omega
  have hb:∀q,0 ≤ q ∧ q < n → 1 ≤ Znth q l1 0 ∧ Znth q l1 0 ≤ 1000000000:=by
    intro q hq;apply perm_bounds values l1 H1 (by intro k hk;apply H5 k;omega) q;omega
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hsp heap hh⟩

theorem proof_of_solver_entail_wit_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_2
  left
  intro values a n l1 H1 H2 H3 H4 H5 H6 H7
  intro heap hh
  have hf:FactorialModState 2 1:=by rfl
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (2 <= 2) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (2 <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((0 : Int) <= 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (1  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (FactorialModState 2 1) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp heap hh⟩

theorem proof_of_solver_entail_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_3
  left
  intro values a n l1 i fact H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have hb:=rem_bounds (fact*i) (mul_nonneg H11 (by omega))
  have hf:=factorial_step i fact (by omega) H11 H13
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : (2 <= (i + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : ((i + 1) <= (n + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((0 : Int) <= (Z.rem (fact * i) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : ((Z.rem (fact * i) 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (FactorialModState (i + 1) (Z.rem (fact * i) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hsp heap hh⟩

theorem proof_of_solver_entail_wit_4 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_4 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_4
  left
  intro values a n l1 i fact H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
  intro heap hh
  have he:i=n+1:=by omega
  have hf:=H13
  rw[he] at hf
  have hg:GroupBoundary l1 0:=Or.inl rfl
  have hp:ContribPrefixSum l1 0 0:=by rfl
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : ((0 : Int) <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((0 : Int) <= fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (fact  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (FactorialModState (n + 1) fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((0 : Int) <= (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : ((0 : Int)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (GroupBoundary (l1) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (ContribPrefixSum (l1) (0 : Int) (0 : Int)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

theorem proof_of_solver_entail_wit_5 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_5 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_5
  left
  intro values a n l1 i fact total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (i  <  n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (i <= i) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (i <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : forall (q : Int), (((i <= q) ∧ (q  <  i)) -> ((Znth q (l1) (0 : Int)) = (Znth i (l1) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((0 : Int) <= fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (fact  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (FactorialModState (n + 1) fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : ((0 : Int) <= total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (total  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (GroupBoundary (l1) i) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (ContribPrefixSum (l1) i total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_solver_entail_wit_6 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_6 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_6
  intro values a n l1 i j fact total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have hnew:∀q,i ≤ q ∧ q < j+1 → Znth q l1 0=Znth i l1 0:=by
    intro q hq;by_cases he:q=j
    · rw[he];exact H1
    · exact H14 q (by omega)
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : ((0 : Int) <= i) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (i  <  n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : (i <= (j + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : ((j + 1) <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : forall (q : Int), (((i <= q) ∧ (q  <  (j + 1))) -> ((Znth q (l1) (0 : Int)) = (Znth i (l1) (0 : Int)))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((0 : Int) <= fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (fact  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (FactorialModState (n + 1) fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : ((0 : Int) <= total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp16 : (total  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp17 : (GroupBoundary (l1) i) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp18 : (ContribPrefixSum (l1) i total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hp16,hp17,hp18,hsp heap hh⟩

theorem proof_of_solver_entail_wit_7_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_7_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_7_1
  left
  intro values a n l1 i j fact total retval H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22 H23 H24 H25
  intro heap hh
  have hval:=H11 i ⟨H14,H15⟩
  have hcnt:=rem_bounds (j-i) (by omega)
  have hv:=rem_bounds (Znth i l1 0) (by omega)
  have hf:=rem_bounds fact H19
  have hprod1:=product_bounds (Z.rem fact 1000000007) retval hf ⟨H1,H2⟩
  have hprod2:=product_bounds (Z.rem (j-i) 1000000007) (Z.rem (Znth i l1 0) 1000000007) hcnt hv
  have hshare:=rem_bounds (Z.rem fact 1000000007*retval) hprod1.1
  have hchunk:=rem_bounds (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) hprod2.1
  have hprod3:=product_bounds _ _ hchunk hshare
  have htotal:=rem_bounds (total+Z.rem (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) 1000000007*Z.rem (Z.rem fact 1000000007*retval) 1000000007) (by omega)
  have hboundary:=group_boundary_next l1 i j H13 ⟨H14,by omega⟩ ⟨H16,by omega⟩ H18 (fun _=>H5)
  have hcg:=count_ge_group l1 i H13 H24 ⟨H14,by omega⟩
  have hgreater:=greater_at_group_end l1 i j H13 ⟨H14,H16⟩ (by omega) H5
  have hcontrib:contrib l1 (Znth i l1 0)=Znth i l1 0*(Zfact n/(n-i)):=by
    unfold contrib;rw[if_pos hgreater,hcg,H10]
  have hs:=share_value n i fact retval ⟨H14,H15⟩ H8 H19 H1 H21 H3
  have hcs:(Znth i l1 0*Z.rem (Z.rem fact 1000000007*retval) 1000000007)%1000000007=contrib l1 (Znth i l1 0)%1000000007:=by
    rw[hs,hcontrib];simp only[Int.mul_emod,Int.emod_emod]
  have hp:=prefix_update l1 i j total (Z.rem (Z.rem fact 1000000007*retval) 1000000007) (Znth i l1 0) ⟨H14,H16⟩ (by omega) H18 H25 rfl hcs
  have hnon:0 ≤ total+Z.rem (Z.rem (j-i) 1000000007*Z.rem (Znth i l1 0) 1000000007) 1000000007*Z.rem (Z.rem fact 1000000007*retval) 1000000007:=by omega
  rw[←rem_eq_mod (j-i) (by omega),←rem_eq_mod (Znth i l1 0) (by omega)] at hp
  rw[←rem_eq_mod _ hprod2.1] at hp
  rw[←rem_eq_mod _ hnon] at hp
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : ((0 : Int) <= ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (((j - 1) + 1) <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((0 : Int) <= fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (fact  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (FactorialModState (n + 1) fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((0 : Int) <= (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : ((Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (GroupBoundary (l1) ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (ContribPrefixSum (l1) ((j - 1) + 1) (Z.rem (total + ((Z.rem ((Z.rem (j - i) 1000000007) * (Z.rem (Znth i l1 (0 : Int)) 1000000007)) 1000000007) * (Z.rem ((Z.rem fact 1000000007) * retval) 1000000007))) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

theorem proof_of_solver_entail_wit_7_2 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_7_2 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_entail_wit_7_2
  left
  intro values a n l1 i j fact total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21
  intro heap hh
  have he:j=Zlength l1:=by omega
  have hboundary:GroupBoundary l1 j:=Or.inr (Or.inl he)
  have hz:=max_group_zero l1 i H9 ⟨H10,by omega⟩ (by intro q hq;exact H14 q (by omega))
  have hex:=prefix_extend l1 i j ⟨H10,H12⟩ (by omega) H14
  rw[hz,Int.mul_zero,Int.add_zero] at hex
  have hp:ContribPrefixSum l1 j total:=by
    change total=(sublist 0 j (contrib_list l1)).sum%1000000007
    rw[hex];exact H21
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : (1 <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (n <= 1000000) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : (n = ((@Zlength Int) (values))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : (((@Zlength Int) ((l1))) = n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp4 : forall (q : Int), ((((0 : Int) <= q) ∧ (q  <  n)) -> ((1 <= (Znth q (l1) (0 : Int))) ∧ ((Znth q (l1) (0 : Int)) <= 1000000000))) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp5 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp6 : ( AUXLib.mono_nondec  (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp7 : ((0 : Int) <= ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp8 : (((j - 1) + 1) <= n) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp9 : ((0 : Int) <= fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp10 : (fact  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp11 : (FactorialModState (n + 1) fact) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp12 : ((0 : Int) <= total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp13 : (total  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp14 : (GroupBoundary (l1) ((j - 1) + 1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp15 : (ContribPrefixSum (l1) ((j - 1) + 1) total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hp2,hp3,hp4,hp5,hp6,hp7,hp8,hp9,hp10,hp11,hp12,hp13,hp14,hp15,hsp heap hh⟩

theorem proof_of_solver_return_wit_1 : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_return_wit_1 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_return_wit_1
  left
  intro values a n l1 i fact total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17
  intro heap hh
  have hs:ContribPrefixSum l1 (Zlength l1) total:=by have he:i=Zlength l1:=(by omega);rw[←he];exact H17
  have hfinal:=spec_of_prefix values l1 total (by omega) H7 hs
  have hsp:
    (naive_C_Rules.IntArray.full a n l1)
    |-- (naive_C_Rules.IntArray.full a n (l1)) := by
    cancel
    all_goals first | exact fun _ h=>h | exact fun _ h=>h.2
  have hp0 : ( SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_lib.Spec  values total) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : (Permutation values (l1)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨l1,hp0,hp1,hsp heap hh⟩

theorem proof_of_solver_partial_solve_wit_4_pure : SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_partial_solve_wit_4_pure := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_goal.solver_partial_solve_wit_4_pure
  left
  intro values a n l1 i j fact total H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 H16 H17 H18 H19 H20 H21 H22
  intro heap hh
  have hb:=rem_bounds (n-i) (by omega)
  have hp0 : ((0 : Int) <= (1000000007 - 2)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp1 : ((1000000007 - 2) <= 1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp2 : ((Z.rem (n - i) 1000000007)  <  1000000007) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  have hp3 : ((0 : Int) <= (Z.rem (n - i) 1000000007)) := by
    first | assumption | rfl | omega | (simp only[Int.sub_zero,Int.add_sub_cancel,Int.sub_add_cancel,Int.sub_self,Int.mul_one,Int.one_mul,Int.add_zero,Zlength_cons,Zlength_nil,INT_MAX,INT_MIN] <;> first | assumption | rfl | omega) | (intro j hj;omega)
  exact ⟨hp2,hp3⟩

end SimpleC.EE.LLM_bench.Codeforces.examples_shard09.P083_938E_max_history_proof_manual
