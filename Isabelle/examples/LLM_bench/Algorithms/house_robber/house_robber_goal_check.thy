theory house_robber_goal_check
  imports house_robber_proof_auto house_robber_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: house_robber_goal.VC_Correct 
  by unfold_locales
    (rule house_robber_goal_vc_proofs)+
end

end
