import SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_proof

namespace SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def swap_simple2_Strategy_Correctness [programVariables : CEnv] : SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_goal.swap_simple2_Strategy_Correct (programVariables := programVariables) where
  swap_simple2_strategy0_correctness := SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_proof.swap_simple2_strategy0_correctness
  swap_simple2_strategy1_correctness := SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_proof.swap_simple2_strategy1_correctness
  swap_simple2_strategy2_correctness := SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_proof.swap_simple2_strategy2_correctness
  swap_simple2_strategy3_correctness := SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_proof.swap_simple2_strategy3_correctness

end SimpleC.EE.QCP_demos_tutorial.swap_simple2_strategy_goal_check
