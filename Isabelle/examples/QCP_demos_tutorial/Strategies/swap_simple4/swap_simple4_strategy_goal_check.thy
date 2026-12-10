theory swap_simple4_strategy_goal_check
  imports swap_simple4_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: swap_simple4_strategy_goal.swap_simple4_Strategy_Correct 
  by unfold_locales
    (rule swap_simple4_strategy_goal_vc_proofs)+
end

end
