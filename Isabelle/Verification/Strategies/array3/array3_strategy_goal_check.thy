theory array3_strategy_goal_check
  imports array3_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: array3_strategy_goal.array3_Strategy_Correct 
  by unfold_locales
    (rule array3_strategy_goal_vc_proofs)+
end

end
