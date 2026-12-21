import SimpleC.EE.QCP_demos_LLM.generated.functional_queue_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.functional_queue_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def functional_queue_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.functional_queue_strategy_goal.functional_queue_Strategy_Correct (programVariables := programVariables) where
  functional_queue_strategy0_correctness := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_strategy_proof.functional_queue_strategy0_correctness
  functional_queue_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.functional_queue_strategy_proof.functional_queue_strategy1_correctness

end SimpleC.EE.QCP_demos_LLM.generated.functional_queue_strategy_goal_check
