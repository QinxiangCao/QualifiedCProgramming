theory sll_strategy_goal_check
  imports sll_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: sll_strategy_goal.sll_Strategy_Correct 
  by unfold_locales
    (rule sll_strategy_goal_vc_proofs)+
end

end
