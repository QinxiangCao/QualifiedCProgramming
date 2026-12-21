import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal
import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_choices
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]



set_option maxHeartbeats 500000
set_option maxRecDepth 3000
set_option Elab.async false
open AUXLib CF00P089 SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC
local instance cf00p089AllOneContext : SacContext := ⟨naive_C_Rules⟩
local instance cf00p089AllOneArch : SacArchContext := ⟨SimpleC.SL.CArch.Arch32⟩
local instance cf00p089AllOneEndian : SacEndianContext := ⟨SimpleC.SL.CArch.BigEndian⟩
local macro "flat_entailer" : tactic => `(tactic|
  ((repeat' _andp_split_right); all_goals first | (_dump_pure_right; skip) | entailer!))

theorem proof_of_solver_return_wit_3 : SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_return_wit_3 := by
  unfold SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_goal.solver_return_wit_3
  left
  intro values n k a i allone PreH1 PreH2 PreH3 PreH4 PreH5 PreH6 PreH7 PreH8 PreH9 PreH10 PreH11 PreH12 PreH13
  change (naive_C_Rules.Int64Array.full a n values)
|--
  “ (Spec k values (n - k)) ”
  &&  (naive_C_Rules.Int64Array.full a n values)
  have hall : ∀ j, 0 ≤ j ∧ j < Zlength values → Znth j values 0=1 := by
    rcases PreH12 with ⟨hf,hv⟩ | ⟨hf,hv⟩
    · intro j hj
      exact hv j (by omega)
    · exact (PreH13 hf).elim
  have hs : Spec k values (n-k) := by
    simpa only [PreH3] using all_one_optimum (show 1 ≤ k ∧ k ≤ Zlength values by omega) hall
  flat_entailer <;> first | assumption | exact True.intro | omega

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P089_1891E_brukhovich_and_exams_proof_manual
