import SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def bst_fp_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_goal.bst_fp_Strategy_Correct (programVariables := programVariables) where
  bst_fp_strategy0_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_proof.bst_fp_strategy0_correctness
  bst_fp_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_proof.bst_fp_strategy1_correctness
  bst_fp_strategy2_correctness := SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_proof.bst_fp_strategy2_correctness

end SimpleC.EE.QCP_demos_LLM.generated.bst_fp_strategy_goal_check
