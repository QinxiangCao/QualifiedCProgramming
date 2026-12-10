theory branch_join_private_condition_goal_check
  imports branch_join_private_condition_proof_auto branch_join_private_condition_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: branch_join_private_condition_goal.VC_Correct 
  by unfold_locales
    (rule branch_join_private_condition_goal_vc_proofs)+
end

end
