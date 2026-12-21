import SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def avl_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_goal.avl_Strategy_Correct (programVariables := programVariables) where
  avl_strategy0_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy0_correctness
  avl_strategy9_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy9_correctness
  avl_strategy12_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy12_correctness
  avl_strategy25_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy25_correctness
  avl_strategy26_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy26_correctness
  avl_strategy7_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy7_correctness
  avl_strategy8_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy8_correctness
  avl_strategy1_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy1_correctness
  avl_strategy2_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy2_correctness
  avl_strategy3_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy3_correctness
  avl_strategy4_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy4_correctness
  avl_strategy10_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy10_correctness
  avl_strategy11_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy11_correctness
  avl_strategy13_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy13_correctness
  avl_strategy15_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy15_correctness
  avl_strategy16_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy16_correctness
  avl_strategy17_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy17_correctness
  avl_strategy5_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy5_correctness
  avl_strategy6_correctness := SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_proof.avl_strategy6_correctness

end SimpleC.EE.QCP_demos_LLM.generated.avl_strategy_goal_check
