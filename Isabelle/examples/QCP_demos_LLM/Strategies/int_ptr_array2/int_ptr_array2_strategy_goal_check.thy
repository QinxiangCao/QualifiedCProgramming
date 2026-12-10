theory int_ptr_array2_strategy_goal_check
  imports int_ptr_array2_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: int_ptr_array2_strategy_goal.int_ptr_array2_Strategy_Correct 
  by unfold_locales
    (rule int_ptr_array2_strategy_goal_vc_proofs)+
end

end
