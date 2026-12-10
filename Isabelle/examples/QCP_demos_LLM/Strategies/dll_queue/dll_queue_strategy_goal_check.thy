theory dll_queue_strategy_goal_check
  imports dll_queue_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: dll_queue_strategy_goal.dll_queue_Strategy_Correct 
  by unfold_locales
    (rule dll_queue_strategy_goal_vc_proofs)+
end

end
