import SimpleC.EE.QCP_demos_LLM.generated.eval_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.eval_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def eval_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.eval_strategy_goal.eval_Strategy_Correct (programVariables := programVariables) where
  eval_strategy0_correctness := SimpleC.EE.QCP_demos_LLM.generated.eval_strategy_proof.eval_strategy0_correctness
  eval_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.eval_strategy_proof.eval_strategy1_correctness

end SimpleC.EE.QCP_demos_LLM.generated.eval_strategy_goal_check
