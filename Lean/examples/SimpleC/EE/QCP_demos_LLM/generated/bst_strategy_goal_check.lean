import SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def bst_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_goal.bst_Strategy_Correct (programVariables := programVariables) where
  bst_strategy0_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_proof.bst_strategy0_correctness
  bst_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_proof.bst_strategy1_correctness
  bst_strategy2_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_proof.bst_strategy2_correctness
  bst_strategy4_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_proof.bst_strategy4_correctness
  bst_strategy5_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_proof.bst_strategy5_correctness

end SimpleC.EE.QCP_demos_LLM.generated.bst_strategy_goal_check
