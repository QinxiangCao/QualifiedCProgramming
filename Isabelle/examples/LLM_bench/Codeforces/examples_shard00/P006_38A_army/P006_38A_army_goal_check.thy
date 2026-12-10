theory P006_38A_army_goal_check
  imports P006_38A_army_proof_auto P006_38A_army_proof_manual
begin

locale VC_Correctness = QCP32BE_Rules 
begin
sublocale verified: P006_38A_army_goal.VC_Correct 
  by unfold_locales
    (rule P006_38A_army_goal_vc_proofs)+
end

end
