theory sll_queue_strategy_goal_check
  imports sll_queue_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: sll_queue_strategy_goal.sll_queue_Strategy_Correct 
  by unfold_locales
    (rule sll_queue_strategy_goal_vc_proofs)+
end

end
