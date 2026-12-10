theory string_strategy_goal_check
  imports string_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: string_strategy_goal.string_Strategy_Correct 
  by unfold_locales
    (rule string_strategy_goal_vc_proofs)+
end

end
