theory coin_change_goal_check
  imports coin_change_proof_auto coin_change_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: coin_change_goal.VC_Correct 
  by unfold_locales
    (rule coin_change_goal_vc_proofs)+
end

end
