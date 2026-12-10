theory array2_ext_strategy_goal_check
  imports array2_ext_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: array2_ext_strategy_goal.array2_ext_Strategy_Correct 
  by unfold_locales
    (rule array2_ext_strategy_goal_vc_proofs)+
end

end
