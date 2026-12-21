import SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof

namespace SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def sll_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_goal.sll_Strategy_Correct (programVariables := programVariables) where
  sll_strategy3_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy3_correctness
  sll_strategy4_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy4_correctness
  sll_strategy5_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy5_correctness
  sll_strategy6_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy6_correctness
  sll_strategy21_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy21_correctness
  sll_strategy22_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy22_correctness
  sll_strategy14_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy14_correctness
  sll_strategy15_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy15_correctness
  sll_strategy16_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy16_correctness
  sll_strategy17_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy17_correctness
  sll_strategy18_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy18_correctness
  sll_strategy19_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy19_correctness
  sll_strategy20_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy20_correctness
  sll_strategy7_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy7_correctness
  sll_strategy10_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy10_correctness
  sll_strategy11_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy11_correctness
  sll_strategy8_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy8_correctness
  sll_strategy9_correctness := SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_proof.sll_strategy9_correctness

end SimpleC.EE.QCP_demos_LLM.generated.sll_strategy_goal_check
