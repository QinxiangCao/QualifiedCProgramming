theory pos_int_pair_strategy_goal_check
  imports pos_int_pair_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: pos_int_pair_strategy_goal.pos_int_pair_Strategy_Correct 
  by unfold_locales
    (rule pos_int_pair_strategy_goal_vc_proofs)+
end

end
