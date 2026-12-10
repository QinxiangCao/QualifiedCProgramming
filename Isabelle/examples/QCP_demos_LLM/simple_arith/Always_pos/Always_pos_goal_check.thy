theory Always_pos_goal_check
  imports Always_pos_proof_auto Always_pos_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: Always_pos_goal.VC_Correct 
  by unfold_locales
    (rule Always_pos_goal_vc_proofs)+
end

end
