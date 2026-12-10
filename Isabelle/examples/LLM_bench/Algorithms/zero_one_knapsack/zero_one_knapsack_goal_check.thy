theory zero_one_knapsack_goal_check
  imports zero_one_knapsack_proof_auto zero_one_knapsack_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: zero_one_knapsack_goal.VC_Correct 
  by unfold_locales
    (rule zero_one_knapsack_goal_vc_proofs)+
end

end
