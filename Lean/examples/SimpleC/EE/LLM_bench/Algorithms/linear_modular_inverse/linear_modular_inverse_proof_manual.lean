import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_goal
import SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_proof_auto
import AUXLib.Arithmetic
import SimpleC.SL.SeparationLogic
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false
namespace SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]
open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_goal
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
open linear_modular_inverse_lib

theorem proof_of_linear_modular_inverse_entail_wit_1 : linear_modular_inverse_entail_wit_1 := by
  pre_process
  all_goals
    have hpref : ModularInversePrefix p 2 [1] := by
      constructor
      · rfl
      · intro index hi
        have hindex : index = 1 := by omega
        subst index
        change CanonicalModularInverse p 1 1
        refine ⟨⟨by omega, by omega⟩, ⟨by decide, by omega⟩, 0, ?_⟩
        simp [Znth]
    Exists ([1] : List Int)
    have hs : ((inverse + 1 * sizeof(INT)) # Int |-> (1 : Int)) |--
        naive_C_Rules.IntArray.seg inverse 1 2 ([1] : List Int) :=
      naive_C_Rules.IntArray.seg_single inverse 1 (1 : Int)
    sep_apply hs
    entailer!

theorem proof_of_linear_modular_inverse_entail_wit_2 : linear_modular_inverse_entail_wit_2 := by
  unfold linear_modular_inverse_entail_wit_2
  right
  pre_process
  have hf := linear_inverse_division_facts__recurrence_core p i PreH2 (by omega)
  have hv := (PreH8.2 (Z.modulo p i) (by have := hf.2.2.1; omega)).2.1
  have hprod := linear_inverse_product_bound__recurrence_core p
    (p - Z.div p i) (Znth (Z.modulo p i-1) values 0) (by omega) hf.2.2.2 hv
  have hpositive := Int.mul_pos hf.2.2.2.1 hv.1
  have hnonneg := Int.le_of_lt hpositive
  entailer!
  all_goals try simp only [zdiv_equiv p i (by omega) (by omega), rem_eq_mod p i (by omega) (by omega)] at *
  all_goals omega

theorem proof_of_linear_modular_inverse_entail_wit_3 : linear_modular_inverse_entail_wit_3 := by
  unfold linear_modular_inverse_entail_wit_3
  right
  pre_process
  have hp0 : 0 ≤ p := by omega
  have hi0 : 0 < i := by omega
  have hq := zdiv_equiv p i hp0 hi0
  have hr := rem_eq_mod p i hp0 hi0
  rw [hq] at PreH6
  rw [hr] at PreH7
  subst quotient remainder
  have hf := linear_inverse_division_facts__recurrence_core p i PreH1 (by omega)
  have hv := (PreH15.2 (Z.modulo p i) (by have := hf.2.2.1; omega)).2.1
  have hpositive := Int.mul_pos hf.2.2.2.1 hv.1
  have hp := linear_inverse_prefix_extend__recurrence_core p i (Z.div p i)
    (Z.modulo p i) values PreH1 (by omega) rfl rfl PreH15
  entailer!
  all_goals try simp only [hq, hr, rem_eq_mod _ p (Int.le_of_lt hpositive) (by omega)]
  all_goals first | exact hp | (rw [Zlength_app, Zlength_cons, Zlength_nil]; omega)

theorem proof_of_linear_modular_inverse_return_wit_1 : linear_modular_inverse_return_wit_1 := by
  unfold linear_modular_inverse_return_wit_1
  right
  pre_process
  have hi : i = p := by omega
  subst i
  Exists values
  entailer!

end SimpleC.EE.LLM_bench.Algorithms.linear_modular_inverse.linear_modular_inverse_proof_manual
