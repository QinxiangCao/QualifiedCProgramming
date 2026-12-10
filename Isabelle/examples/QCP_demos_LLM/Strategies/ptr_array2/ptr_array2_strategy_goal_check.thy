theory ptr_array2_strategy_goal_check
  imports ptr_array2_strategy_proof
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: ptr_array2_strategy_goal.ptr_array2_Strategy_Correct 
  by unfold_locales
    (rule ptr_array2_strategy_goal_vc_proofs)+
end

end
