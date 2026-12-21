import SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def ptr_array2_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_goal.ptr_array2_Strategy_Correct (programVariables := programVariables) where
  ptr_array2_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_proof.ptr_array2_strategy1_correctness
  ptr_array2_strategy4_correctness := SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_proof.ptr_array2_strategy4_correctness
  ptr_array2_strategy5_correctness := SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_proof.ptr_array2_strategy5_correctness
  ptr_array2_strategy2_correctness := SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_proof.ptr_array2_strategy2_correctness

end SimpleC.EE.QCP_demos_LLM.generated.ptr_array2_strategy_goal_check
