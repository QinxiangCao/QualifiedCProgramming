import SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof

namespace SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def strstr_rel_cleanup_Strategy_Correctness [programVariables : CEnv] : SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal.strstr_rel_cleanup_Strategy_Correct (programVariables := programVariables) where
  strstr_rel_cleanup_strategy1_correctness := SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof.strstr_rel_cleanup_strategy1_correctness
  strstr_rel_cleanup_strategy2_correctness := SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_proof.strstr_rel_cleanup_strategy2_correctness

end SimpleC.stdlib.musl.strstr_rel_cleanup_strategy_goal_check
