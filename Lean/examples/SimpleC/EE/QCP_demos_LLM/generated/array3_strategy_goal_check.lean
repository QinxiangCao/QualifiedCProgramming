import SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def array3_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_goal.array3_Strategy_Correct (programVariables := programVariables) where
  array3_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy1_correctness
  array3_strategy2_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy2_correctness
  array3_strategy6_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy6_correctness
  array3_strategy4_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy4_correctness
  array3_strategy5_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy5_correctness
  array3_strategy3_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy3_correctness
  array3_strategy7_correctness := SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_proof.array3_strategy7_correctness

end SimpleC.EE.QCP_demos_LLM.generated.array3_strategy_goal_check
