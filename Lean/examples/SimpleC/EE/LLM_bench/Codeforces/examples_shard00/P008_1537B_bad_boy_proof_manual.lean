import SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_goal

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000
set_option linter.unusedVariables false

namespace SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_proof_manual

variable [programVariables : SimpleC.SL.CNotation.CEnv]

open AUXLib SimpleC.SL.CNotation SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib SimpleC.SL.SeparationLogic
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_goal
open SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_lib
open scoped SimpleC.SL.SAC
local instance : SacContext := ⟨naive_C_Rules⟩
private noncomputable abbrev int64Array := naive_C_Rules.Int64Array

theorem proof_of_solver_return_wit_1 : solver_return_wit_1 := by
  right
  intro start n m i j out _ _ _ _ _ _ hn hnmax hm hmmax hi hj hilo hihi hjlo hjhi
  have hs : InRoom n m start := by
    dsimp [InRoom, zpair_fst, zpair_snd] at *
    omega
  have hspec := opposite_corners_spec__final_result n m start hn hm hs
  Exists ((1, 1) : Int × Int) ((n, m) : Int × Int)
  simp only [zpair_fst, zpair_snd]
  split_pure_spatial
  · rel_rw [int64Array.full_unfold out 4 ([1, n, m] : List Int) (1 : Int),
      int64Array.seg_unfold out 1 4 ([n, m] : List Int) (1 : Int),
      int64Array.seg_unfold out (1 + 1) 4 [m] n,
      int64Array.seg_unfold out ((1 + 1) + 1) 4 [] m]
    simp only [Int.reduceAdd]
    rel_rw [
      int64Array.seg_empty out 4]
    LLM_pre_process (omega)
    simp only [Int.zero_mul, Int.add_zero] at *
    split_pure_spatial
    · simp only [show SacContext.endian = naive_C_Rules.Endian from rfl,
        show SacContext.rules = naive_C_Rules.toSeparationLogicSig from rfl]
      cancel
    · split_pures <;> dump_pre_spatial <;> first | assumption | trivial
  · dump_pre_spatial
    exact hspec

end SimpleC.EE.LLM_bench.Codeforces.examples_shard00.P008_1537B_bad_boy_proof_manual
