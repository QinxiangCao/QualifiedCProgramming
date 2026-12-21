import SimpleC.Verification.int_ptr_array2_strategy_proof

namespace SimpleC.Verification.int_ptr_array2_strategy_goal_check

open AUXLib
open SimpleC.SL.CNotation
open SimpleC.SL.CommonAssertion
open SimpleC.SL.CommonAssertion.DerivedPredSig
open SimpleC.SL.CommonAssertion.SeparationLogicSig
open SimpleC.SL.IntLib
open SimpleC.SL.SeparationLogic
open scoped SimpleC SimpleC.SL.SAC CoqZ

def int_ptr_array2_Strategy_Correctness [programVariables : CEnv] : SimpleC.Verification.int_ptr_array2_strategy_goal.int_ptr_array2_Strategy_Correct (programVariables := programVariables) where
  int_ptr_array2_strategy1_correctness := SimpleC.Verification.int_ptr_array2_strategy_proof.int_ptr_array2_strategy1_correctness
  int_ptr_array2_strategy4_correctness := SimpleC.Verification.int_ptr_array2_strategy_proof.int_ptr_array2_strategy4_correctness

end SimpleC.Verification.int_ptr_array2_strategy_goal_check
