theory branch_destruct_goal_check
  imports branch_destruct_proof_auto branch_destruct_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: branch_destruct_goal.VC_Correct 
  by unfold_locales
    (rule branch_destruct_goal_vc_proofs)+
end

end
