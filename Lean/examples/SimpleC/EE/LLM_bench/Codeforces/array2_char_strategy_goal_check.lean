import SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof

namespace SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def array2_char_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal.array2_char_Strategy_Correct (programVariables := programVariables) where
  array2_char_strategy1_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy1_correctness
  array2_char_strategy6_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy6_correctness
  array2_char_strategy7_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy7_correctness
  array2_char_strategy4_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy4_correctness
  array2_char_strategy5_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy5_correctness
  array2_char_strategy2_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy2_correctness
  array2_char_strategy8_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy8_correctness
  array2_char_strategy9_correctness := SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_proof.array2_char_strategy9_correctness

end SimpleC.EE.LLM_bench.Codeforces.array2_char_strategy_goal_check
