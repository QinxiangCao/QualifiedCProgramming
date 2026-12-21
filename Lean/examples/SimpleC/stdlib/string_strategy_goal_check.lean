import SimpleC.stdlib.string_strategy_proof

namespace SimpleC.stdlib.string_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def string_Strategy_Correctness [programVariables : CEnv] : SimpleC.stdlib.string_strategy_goal.string_Strategy_Correct (programVariables := programVariables) where
  string_strategy1_correctness := SimpleC.stdlib.string_strategy_proof.string_strategy1_correctness
  string_strategy2_correctness := SimpleC.stdlib.string_strategy_proof.string_strategy2_correctness

end SimpleC.stdlib.string_strategy_goal_check
