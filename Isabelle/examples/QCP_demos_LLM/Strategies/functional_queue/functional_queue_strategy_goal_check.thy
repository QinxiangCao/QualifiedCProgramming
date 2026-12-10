theory functional_queue_strategy_goal_check
  imports functional_queue_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: functional_queue_strategy_goal.functional_queue_Strategy_Correct 
  by unfold_locales
    (rule functional_queue_strategy_goal_vc_proofs)+
end

end
